import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.MipsProg
import CakeML.Compiler.Bootstrap.Translation.X64Prog
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.X64.X64Target
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.AsmSize
import CakeML.Prelude.BagExtra
import CakeML.Prelude.BagImage
import CakeML.Prelude.BagOrder
import CakeML.Prelude.BasisOperations
import CakeML.Prelude.Byte
import CakeML.Prelude.CandleLists
import CakeML.Prelude.CardinalSets
import CakeML.Prelude.CollectionOverloads
import CakeML.Prelude.Core
import CakeML.Prelude.Cv
import CakeML.Prelude.CvInference
import CakeML.Prelude.DatatypeSets
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Ieee
import CakeML.Prelude.IeeeConversions
import CakeML.Prelude.IndexedListRelations
import CakeML.Prelude.InferenceSizes
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.PatternMatches
import CakeML.Prelude.PredSet
import CakeML.Prelude.PredSetExtra
import CakeML.Prelude.PrefixLub
import CakeML.Prelude.PrimitiveEliminators
import CakeML.Prelude.RatBasis
import CakeML.Prelude.Real
import CakeML.Prelude.Recursion
import CakeML.Prelude.RichList
import CakeML.Prelude.RichListSublist
import CakeML.Prelude.SemanticsSizes
import CakeML.Prelude.Specification
import CakeML.Prelude.Sptree
import CakeML.Prelude.String
import CakeML.Prelude.Toto
import CakeML.Prelude.Transfer
import CakeML.Prelude.Translator
import CakeML.Prelude.TypeDefinition
import CakeML.Prelude.WordDivision
import CakeML.Prelude.WordHexString
import CakeML.Prelude.WordLangSizes
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Bootstrap.Translation.Generated.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Generated.MipsProg6
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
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

/- HOL4: x64_enc_const_v =
  Closure (merge_env empty_env (merge_env mipsProg_env_70 init_env)) «v14»
    (Fun «v13»
       (Let (SOME «v12»)
          (App (Arith (Shift Lsr) (WordT W8))
             [App (Arith And (WordT W8))
                [Lit (Word8 112w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [If (App (Test (Compare Lt) IntT) [Var (Short «v14»); Lit (IntLit 16)]) (Var (Short «v14»))
                         (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)])
          (Let (SOME «v11»)
             (App (Arith And (WordT W8))
                [Lit (Word8 16w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v14»); Lit (IntLit 16)]) (Var (Short «v14»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]])
             (Let (SOME «v10») (App (FromTo IntT (WordT W64)) [Var (Short «v13»)])
                (If (App (Test Equal (WordT W64)) [Var (Short «v10»); Lit (Word64 0w)])
                   (Mat
                      (App ListAppend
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
                                                             [Var (Short «v14»); Lit (IntLit 16)]) (Var (Short «v14»))
                                                          (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                               Lit (Word8 4w)]; Lit (Word8 2w)]]; Var (Short «v11»)]]; Lit (Word8 0w)])
                            (Con (SOME (Short «[]»)) [])
                            (Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 7w);
                                      App (Arith (Shift Lsr) (WordT W8))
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
                                                                   [Var (Short «v14»); Lit (IntLit 16)])
                                                                (Var (Short «v14»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                                        Lit (Word8 7w)]; Lit (Word8 4w)]; Lit (Word8 2w)]];
                                            Var (Short «v11»)]; Lit (Word8 4w)]]; Lit (Word8 64w)];
                                Con (SOME (Short «[]»)) []]);
                          Con (SOME (Short «::»))
                            [Lit (Word8 49w);
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [Var (Short «v12»);
                                   App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8)) [Var (Short «v12»); Lit (Word8 3w)];
                                      Lit (Word8 192w)]]; Con (SOME (Short «[]»)) []]]])
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])])
                   (Mat
                      (Mat
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x1FFFFFFFFw);
                                      App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v10»); Lit (Word64 31w)]];
                                   Lit (Word64 31w)]; Lit (Word64 0w)])
                            (If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                      Var (Short «v10»)])
                                  (App Opapp
                                     [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v10»)];
                                      Lit (Word64 0x7FFFFFFFw)]))
                               (Con (SOME (Short «Some»))
                                  [Con NONE
                                     [If
                                        (App (Test Equal (WordT W8))
                                           [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v11»)];
                                            Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                                        (Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 7w);
                                                  If (App (Test Equal (WordT W8)) [Var (Short «v11»); Lit (Word8 16w)])
                                                    (Lit (Word8 1w)) (Lit (Word8 0w))]; Lit (Word8 64w)];
                                            Con (SOME (Short «[]»)) []]);
                                      Con NONE
                                        [Lit (Word8 1w);
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w); Var (Short «v10»)]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 255w);
                                                              App (Arith (Shift Lsr) (WordT W64))
                                                                [Var (Short «v10»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                  Lit (Word8 0w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [Var (Short «v10»); Lit (Word64 16w)]];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [Var (Short «v10»); Lit (Word64 24w)]];
                                                                 Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                     Con (SOME (Short «[]»)) []]]]]]]]) (Con (SOME (Short «None»)) []))
                            (Con (SOME (Short «Some»))
                               [Con NONE
                                  [Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [If (App (Test Equal (WordT W8)) [Var (Short «v11»); Lit (Word8 16w)])
                                           (Lit (Word8 1w)) (Lit (Word8 0w)); Lit (Word8 72w)];
                                      Con (SOME (Short «[]»)) []];
                                   Con NONE
                                     [Lit (Word8 1w);
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v10»)];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 255w);
                                                           App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v10»); Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 255w);
                                                              App (Arith (Shift Lsr) (WordT W64))
                                                                [Var (Short «v10»); Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                  Lit (Word8 0w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [Var (Short «v10»); Lit (Word64 24w)]];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [Var (Short «v10»); Lit (Word64 32w)]];
                                                                 Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [Var (Short «v10»); Lit (Word64 40w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [Lit (Word64 255w);
                                                                          App (Arith (Shift Lsr) (WordT W64))
                                                                            [Var (Short «v10»); Lit (Word64 48w)]];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «::»))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                   [App (FromTo (WordT W64) IntT)
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [Lit (Word64 255w);
                                                                             App (Arith (Shift Lsr) (WordT W64))
                                                                               [Var (Short «v10»); Lit (Word64 56w)]];
                                                                          Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                              Con (SOME (Short «[]»)) []]]]]]]]]]]]))
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                           Mat (Var (Short «v7»))
                             [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                               Mat (Var (Short «v5»))
                                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                   App ListAppend
                                     [App ListAppend
                                        [Var (Short «v6»);
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [Var (Short «v12»);
                                               App (Arith Or (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Lit (Word8 8w);
                                                     App (Arith (Shift Lsl) (WordT W8))
                                                       [Var (Short «v4»); Lit (Word8 3w)]]; Lit (Word8 176w)]];
                                            Con (SOME (Short «[]»)) []]]; Var (Short «v3»)])])])])
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                       (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                        Con (SOME (Short «::»)) [Var (Short «v9»); Var (Short «v8»)])])))))) -/
def x64_enc_const_v : v :=
  Closure (merge_env empty_env (merge_env mipsProg_env_70 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v13"))
      (Let (some (implode (lit "v12")))
        (App (ast.Arith (ast.Shift Lsr) (WordT W8))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 112)),
                App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [If
                          (App (ast.Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "v14"))), Lit (IntLit (int_of_num 16))])
                          (Ident («namespace».Short (implode (lit "v14")))) (Lit (IntLit (int_of_num 0)))],
                    Lit (Word8 (n2w 4))]],
            Lit (Word8 (n2w 4))])
        (Let (some (implode (lit "v11")))
          (App (ast.Arith ast.And (WordT W8))
            [Lit (Word8 (n2w 16)),
              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [If
                                (App (ast.Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v14"))), Lit (IntLit (int_of_num 16))])
                                (Ident («namespace».Short (implode (lit "v14")))) (Lit (IntLit (int_of_num 0)))],
                          Lit (Word8 (n2w 4))],
                      Lit (Word8 (n2w 7))],
                  Lit (Word8 (n2w 4))]])
          (Let (some (implode (lit "v10")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v13")))])
            (If
              (App (ast.Test ast.Equal (WordT W64))
                [Ident («namespace».Short (implode (lit "v10"))), Lit (Word64 (n2w 0))])
              (Mat
                (App ListAppend
                  [If
                      (App (ast.Test ast.Equal (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [Lit (Word8 (n2w 112)),
                              App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [Lit (Word8 (n2w 64)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [If
                                                            (App (ast.Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "v14"))),
                                                                Lit (IntLit (int_of_num 16))])
                                                            (Ident («namespace».Short (implode (lit "v14"))))
                                                            (Lit (IntLit (int_of_num 0)))],
                                                      Lit (Word8 (n2w 4))],
                                                  Lit (Word8 (n2w 7))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 2))]],
                                  Ident («namespace».Short (implode (lit "v11")))]],
                          Lit (Word8 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 7)),
                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                                                      [Ident («namespace».Short (implode (lit "v14"))),
                                                                        Lit (IntLit (int_of_num 16))])
                                                                    (Ident («namespace».Short (implode (lit "v14"))))
                                                                    (Lit (IntLit (int_of_num 0)))],
                                                              Lit (Word8 (n2w 4))],
                                                          Lit (Word8 (n2w 7))],
                                                      Lit (Word8 (n2w 4))],
                                                  Lit (Word8 (n2w 2))]],
                                          Ident («namespace».Short (implode (lit "v11")))],
                                      Lit (Word8 (n2w 4))]],
                              Lit (Word8 (n2w 64))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 49)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [Ident («namespace».Short (implode (lit "v12"))),
                                App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [Ident («namespace».Short (implode (lit "v12"))), Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 192))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v1")))])])
              (Mat
                (Mat
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [Lit (Word64 (n2w 8589934591)),
                                App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [Ident («namespace».Short (implode (lit "v10"))), Lit (Word64 (n2w 31))]],
                            Lit (Word64 (n2w 31))],
                        Lit (Word64 (n2w 0))])
                    (If
                      (Log Andalso
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "arm8Prog"))
                                    («namespace».Short (implode (lit "word_le_1")))),
                                Lit (Word64 (n2w 18446744071562067968))],
                            Ident («namespace».Short (implode (lit "v10")))])
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "arm8Prog"))
                                    («namespace».Short (implode (lit "word_le_1")))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Lit (Word64 (n2w 2147483647))]))
                      (Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [If
                                (App (ast.Test ast.Equal (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 112)), Ident («namespace».Short (implode (lit "v11")))],
                                    Lit (Word8 (n2w 0))])
                                (Con (some («namespace».Short (implode (lit "[]")))) [])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [Lit (Word8 (n2w 7)),
                                            If
                                              (App (ast.Test ast.Equal (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v11"))), Lit (Word8 (n2w 16))])
                                              (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0)))],
                                        Lit (Word8 (n2w 64))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]),
                              Con none
                                [Lit (Word8 (n2w 1)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 255)),
                                                          Ident («namespace».Short (implode (lit "v10")))],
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
                                                                [Ident («namespace».Short (implode (lit "v10"))),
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
                                                                    [Ident («namespace».Short (implode (lit "v10"))),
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v10"))),
                                                                          Lit (Word64 (n2w 24))]],
                                                                  Lit (Word64 (n2w 0))]]],
                                                      Lit (Word8 (n2w 0))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                      (Con (some («namespace».Short (implode (lit "None")))) []))
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
                                  [If
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [Ident («namespace».Short (implode (lit "v11"))), Lit (Word8 (n2w 16))])
                                      (Lit (Word8 (n2w 1))) (Lit (Word8 (n2w 0))),
                                    Lit (Word8 (n2w 72))],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con none
                              [Lit (Word8 (n2w 1)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 255)),
                                                        Ident («namespace».Short (implode (lit "v10")))],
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
                                                              [Ident («namespace».Short (implode (lit "v10"))),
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
                                                                  [Ident («namespace».Short (implode (lit "v10"))),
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
                                                                      [Ident («namespace».Short (implode (lit "v10"))),
                                                                        Lit (Word64 (n2w 24))]],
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
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v10"))),
                                                                            Lit (Word64 (n2w 32))]],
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
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v10"))),
                                                                                Lit (Word64 (n2w 40))]],
                                                                        Lit (Word64 (n2w 0))]]],
                                                            Lit (Word8 (n2w 0))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [App (FromTo (WordT W64) IntT)
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (ast.Arith ast.And (WordT W64))
                                                                              [Lit (Word64 (n2w 255)),
                                                                                App
                                                                                  (ast.Arith (ast.Shift Lsr)
                                                                                    (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v10"))),
                                                                                    Lit (Word64 (n2w 48))]],
                                                                            Lit (Word64 (n2w 0))]]],
                                                                Lit (Word8 (n2w 0))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [App (FromTo (WordT W64) IntT)
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (ast.Arith ast.And (WordT W64))
                                                                                  [Lit (Word64 (n2w 255)),
                                                                                    App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v10"))),
                                                                                        Lit (Word64 (n2w 56))]],
                                                                                Lit (Word64 (n2w 0))]]],
                                                                    Lit (Word8 (n2w 0))],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]]]]]]]]]]))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                      Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  App ListAppend
                                    [App ListAppend
                                        [Ident («namespace».Short (implode (lit "v6"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.Or (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  App (ast.Arith ast.Or (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [Lit (Word8 (n2w 8)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Lit (Word8 (n2w 3))]],
                                                      Lit (Word8 (n2w 176))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Ident («namespace».Short (implode (lit "v3")))])])])])
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v9"))),
                        Ident («namespace».Short (implode (lit "v8")))])]))))))

/- HOL4: x64Prog_env = write «x64_enc_const» x64_enc_const_v empty_env -/
def x64Prog_env : sem_env v := write (implode (lit "x64_enc_const")) x64_enc_const_v empty_env

/- HOL4: x64_enc_Skip = x64_enc (Inst Skip) -/
def x64_enc_Skip : List (word (Fin 8)) := x64_enc (Inst Skip)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def x64_enc_skip_v : v := (HOL.Aux.specPick fun x => LIST_TYPE WORD x64_enc_Skip x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env x64Prog_env (merge_env mipsProg_env_70 init_env))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 144)), Con (some («namespace».Short (implode (lit "[]")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 144)), Con (some («namespace».Short (implode (lit "[]")))) []]) →
          refs' = [])).val

/- HOL4: x64Prog_env_0 = write «x64_enc_skip» x64_enc_skip_v x64Prog_env -/
def x64Prog_env_0 : sem_env v := write (implode (lit "x64_enc_skip")) x64_enc_skip_v x64Prog_env

/- HOL4: x64_enc_loc_v =
  Closure (merge_env x64Prog_env_0 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v2»
       (Let (SOME «v1»)
          (App (Arith Add (WordT W64))
             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 0xFFFFFFFFFFFFFFF9w)])
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [Lit (Word8 16w);
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                        (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                             Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)];
              Con (SOME (Short «::»))
                [Lit (Word8 141w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 112w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                        (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                          Lit (Word8 3w)]; Lit (Word8 5w)];
                    If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v1»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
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
                                            App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 8w)]];
                                         Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 16w)]];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]) (Con (SOME (Short «[]»)) [])]]]))) -/
def x64_enc_loc_v : v :=
  Closure (merge_env x64Prog_env_0 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Let (some (implode (lit "v1")))
        (App (ast.Arith ast.Add (WordT W64))
          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
            Lit (Word64 (n2w 18446744073709551609))])
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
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
                                                [Ident («namespace».Short (implode (lit "v3"))),
                                                  Lit (IntLit (int_of_num 16))])
                                              (Ident («namespace».Short (implode (lit "v3"))))
                                              (Lit (IntLit (int_of_num 0)))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 7))],
                                Lit (Word8 (n2w 4))]],
                        Lit (Word8 (n2w 4))],
                    Lit (Word8 (n2w 2))],
                Lit (Word8 (n2w 72))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 141)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        Lit (Word8 (n2w 5))],
                    If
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])]]])))

/- HOL4: x64Prog_env_1 = write «x64_enc_loc» x64_enc_loc_v x64Prog_env_0 -/
def x64Prog_env_1 : sem_env v := write (implode (lit "x64_enc_loc")) x64_enc_loc_v x64Prog_env_0

/- HOL4: x64_enc_call_v =
  Closure (merge_env x64Prog_env_1 (merge_env mipsProg_env_70 init_env)) «v1»
    (Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]) -/
def x64_enc_call_v : v :=
  Closure (merge_env x64Prog_env_1 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: x64Prog_env_2 = write «x64_enc_call» x64_enc_call_v x64Prog_env_1 -/
def x64Prog_env_2 : sem_env v := write (implode (lit "x64_enc_call")) x64_enc_call_v x64Prog_env_1

/- HOL4: x64_enc_jumpcmp_nottest_imm_v =
  Closure (merge_env x64Prog_env_2 (merge_env mipsProg_env_70 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v2»)
             (App (Arith Add (WordT W64))
                [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                 App (FromTo IntT (WordT W64))
                   [App (Arith Mul IntT)
                      [Lit (IntLit 18446744073709551615);
                       If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)]) (Lit (IntLit 12)) (Lit (IntLit 13))]]])
             (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v3»)])
                (App ListAppend
                   [App ListAppend
                      [If
                         (Log Orelse (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
                            (App (Test (Compare Geq) IntT) [Var (Short «v5»); Lit (IntLit 16)]))
                         (If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [Lit (Word8 72w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 169w);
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
                            (Con (SOME (Short «[]»)) []))
                         (If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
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
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [If
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v5»); Lit (IntLit 16)])
                                                       (Var (Short «v5»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                               Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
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
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v5»); Lit (IntLit 16)])
                                                       (Var (Short «v5»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                            Lit (Word8 4w)]; Lit (Word8 192w)];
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
                                                                   [Var (Short «v1»); Lit (Word64 24w)]];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]) (Con (SOME (Short «[]»)) []));
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 133w); Con (SOME (Short «[]»)) []]]];
                    If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v2»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v2»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v2»)];
                                      Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 255w);
                                            App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 8w)]];
                                         Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 16w)]];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v2»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]) (Con (SOME (Short «[]»)) [])]))))) -/
def x64_enc_jumpcmp_nottest_imm_v : v :=
  Closure (merge_env x64Prog_env_2 (merge_env mipsProg_env_70 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v2")))
          (App (ast.Arith ast.Add (WordT W64))
            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
              App (FromTo IntT (WordT W64))
                [App (ast.Arith ast.Mul IntT)
                    [Lit (IntLit (int_of_num 18446744073709551615)),
                      If
                        (App (ast.Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13)))]]])
          (Let (some (implode (lit "v1")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))])
            (App ListAppend
              [App ListAppend
                  [If
                      (Log Orelse
                        (App (ast.Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                        (App (ast.Test (Compare Geq) IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 16))]))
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
                              [Lit (Word8 (n2w 169)),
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
                        (Con (some («namespace».Short (implode (lit "[]")))) []))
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
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "v5"))),
                                                              Lit (IntLit (int_of_num 16))])
                                                          (Ident («namespace».Short (implode (lit "v5"))))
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
                                                            [Ident («namespace».Short (implode (lit "v5"))),
                                                              Lit (IntLit (int_of_num 16))])
                                                          (Ident («namespace».Short (implode (lit "v5"))))
                                                          (Lit (IntLit (int_of_num 0)))],
                                                    Lit (Word8 (n2w 4))]],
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
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v1"))),
                                                                            Lit (Word64 (n2w 24))]],
                                                                    Lit (Word64 (n2w 0))]]],
                                                        Lit (Word8 (n2w 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                        (Con (some («namespace».Short (implode (lit "[]")))) [])),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 133)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                If
                  (Log Andalso
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Lit (Word64 (n2w 18446744071562067968))],
                        Ident («namespace».Short (implode (lit "v2")))])
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word64 (n2w 2147483647))]))
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v2")))],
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
                                                [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 8))]],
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
                                                    [Ident («namespace».Short (implode (lit "v2"))),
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
                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                          Lit (Word64 (n2w 24))]],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                  (Con (some («namespace».Short (implode (lit "[]")))) [])])))))

/- HOL4: x64Prog_env_3 = write «x64_enc_jumpcmp_nottest_imm» x64_enc_jumpcmp_nottest_imm_v x64Prog_env_2 -/
def x64Prog_env_3 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_nottest_imm")) x64_enc_jumpcmp_nottest_imm_v x64Prog_env_2

/- HOL4: x64_enc_jumpcmp_notless_imm_v =
  Closure (merge_env x64Prog_env_3 (merge_env mipsProg_env_70 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Let (SOME «v4»)
             (App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 255w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 0w)]]];
                 Lit (Word8 0w)])
             (Let (SOME «v3») (App (FromTo IntT (WordT W64)) [Var (Short «v6»)])
                (Let (SOME «v2»)
                   (App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [If (App (Test (Compare Lt) IntT) [Var (Short «v7»); Lit (IntLit 16)]) (Var (Short «v7»))
                            (Lit (IntLit 0))]; Lit (Word8 4w)])
                   (Let (SOME «v1»)
                      (App (Arith Add (WordT W64))
                         [Var (Short «v3»);
                          App (FromTo IntT (WordT W64))
                            [App (Arith Mul IntT)
                               [Lit (IntLit 18446744073709551615);
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»));
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
                                  (Lit (IntLit 10))
                                  (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Lit (IntLit 12))
                                     (Lit (IntLit 13)))]]])
                      (App ListAppend
                         [App ListAppend
                            [If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                      App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»));
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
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
                                              [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                               Lit (Word8 4w)]; Lit (Word8 248w)];
                                         Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]])
                               (If
                                  (Log Orelse (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                                     (App (Test (Compare Geq) IntT) [Var (Short «v7»); Lit (IntLit 16)]))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [Lit (Word8 72w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 61w);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v4»);
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                    Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                     Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «[]»)) []]]]]]]) (Con (SOME (Short «[]»)) []))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                                               Lit (Word8 4w)]; Lit (Word8 72w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 129w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                                     Lit (Word8 4w)]; Lit (Word8 248w)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v4»);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 16w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [Lit (Word64 255w);
                                                                          App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «[]»)) []]]]]]]])
                                     (Con (SOME (Short «[]»)) [])));
                             Con (SOME (Short «::»))
                               [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 141w); Con (SOME (Short «[]»)) []]]];
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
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
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]))))))) -/
def x64_enc_jumpcmp_notless_imm_v : v :=
  Closure (merge_env x64Prog_env_3 (merge_env mipsProg_env_70 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Let (some (implode (lit "v4")))
          (App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 255)),
                              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                          Lit (Word64 (n2w 0))]]],
              Lit (Word8 (n2w 0))])
          (Let (some (implode (lit "v3")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v2")))
              (App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))])
                        (Ident («namespace».Short (implode (lit "v7")))) (Lit (IntLit (int_of_num 0)))],
                  Lit (Word8 (n2w 4))])
              (Let (some (implode (lit "v1")))
                (App (ast.Arith ast.Add (WordT W64))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    App (FromTo IntT (WordT W64))
                      [App (ast.Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 18446744073709551615)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744073709551488))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 127))]))
                              (Lit (IntLit (int_of_num 10)))
                              (If
                                (App (ast.Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13))))]]])
                (App ListAppend
                  [App ListAppend
                      [If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    Lit (Word64 (n2w 18446744073709551488))],
                                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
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
                                          Lit (Word8 (n2w 248))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (If
                            (Log Orelse
                              (App (ast.Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Test (Compare Geq) IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))]))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 72)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 61)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 255)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v5")))],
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
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Lit (Word64 (n2w 24))]],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 4))]],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 72))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 129)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 112)),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 248))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [Lit (Word64 (n2w 255)),
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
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
                                                                              App
                                                                                (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Lit (Word64 (n2w 24))]],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 141)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    If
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])])))))))

/- HOL4: x64Prog_env_4 = write «x64_enc_jumpcmp_notless_imm» x64_enc_jumpcmp_notless_imm_v x64Prog_env_3 -/
def x64Prog_env_4 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_notless_imm")) x64_enc_jumpcmp_notless_imm_v x64Prog_env_3

/- HOL4: x64_enc_jumpcmp_notlower_imm_v =
  Closure (merge_env x64Prog_env_4 (merge_env mipsProg_env_70 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Let (SOME «v4»)
             (App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 255w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 0w)]]];
                 Lit (Word8 0w)])
             (Let (SOME «v3») (App (FromTo IntT (WordT W64)) [Var (Short «v6»)])
                (Let (SOME «v2»)
                   (App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [If (App (Test (Compare Lt) IntT) [Var (Short «v7»); Lit (IntLit 16)]) (Var (Short «v7»))
                            (Lit (IntLit 0))]; Lit (Word8 4w)])
                   (Let (SOME «v1»)
                      (App (Arith Add (WordT W64))
                         [Var (Short «v3»);
                          App (FromTo IntT (WordT W64))
                            [App (Arith Mul IntT)
                               [Lit (IntLit 18446744073709551615);
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»));
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
                                  (Lit (IntLit 10))
                                  (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Lit (IntLit 12))
                                     (Lit (IntLit 13)))]]])
                      (App ListAppend
                         [App ListAppend
                            [If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                      App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»));
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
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
                                              [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                               Lit (Word8 4w)]; Lit (Word8 248w)];
                                         Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]])
                               (If
                                  (Log Orelse (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                                     (App (Test (Compare Geq) IntT) [Var (Short «v7»); Lit (IntLit 16)]))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [Lit (Word8 72w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 61w);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v4»);
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                    Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                     Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «[]»)) []]]]]]]) (Con (SOME (Short «[]»)) []))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                                               Lit (Word8 4w)]; Lit (Word8 72w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 129w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                                     Lit (Word8 4w)]; Lit (Word8 248w)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v4»);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 16w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [Lit (Word64 255w);
                                                                          App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «[]»)) []]]]]]]])
                                     (Con (SOME (Short «[]»)) [])));
                             Con (SOME (Short «::»))
                               [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 131w); Con (SOME (Short «[]»)) []]]];
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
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
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]))))))) -/
def x64_enc_jumpcmp_notlower_imm_v : v :=
  Closure (merge_env x64Prog_env_4 (merge_env mipsProg_env_70 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Let (some (implode (lit "v4")))
          (App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 255)),
                              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                          Lit (Word64 (n2w 0))]]],
              Lit (Word8 (n2w 0))])
          (Let (some (implode (lit "v3")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v2")))
              (App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))])
                        (Ident («namespace».Short (implode (lit "v7")))) (Lit (IntLit (int_of_num 0)))],
                  Lit (Word8 (n2w 4))])
              (Let (some (implode (lit "v1")))
                (App (ast.Arith ast.Add (WordT W64))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    App (FromTo IntT (WordT W64))
                      [App (ast.Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 18446744073709551615)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744073709551488))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 127))]))
                              (Lit (IntLit (int_of_num 10)))
                              (If
                                (App (ast.Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13))))]]])
                (App ListAppend
                  [App ListAppend
                      [If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    Lit (Word64 (n2w 18446744073709551488))],
                                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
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
                                          Lit (Word8 (n2w 248))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (If
                            (Log Orelse
                              (App (ast.Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Test (Compare Geq) IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))]))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 72)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 61)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 255)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v5")))],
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
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Lit (Word64 (n2w 24))]],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 4))]],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 72))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 129)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 112)),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 248))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [Lit (Word64 (n2w 255)),
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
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
                                                                              App
                                                                                (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Lit (Word64 (n2w 24))]],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 131)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    If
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])])))))))

/- HOL4: x64Prog_env_5 = write «x64_enc_jumpcmp_notlower_imm» x64_enc_jumpcmp_notlower_imm_v x64Prog_env_4 -/
def x64Prog_env_5 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_notlower_imm")) x64_enc_jumpcmp_notlower_imm_v x64Prog_env_4

/- HOL4: x64_enc_jumpcmp_notequal_imm_v =
  Closure (merge_env x64Prog_env_5 (merge_env mipsProg_env_70 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Let (SOME «v4»)
             (App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 255w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 0w)]]];
                 Lit (Word8 0w)])
             (Let (SOME «v3») (App (FromTo IntT (WordT W64)) [Var (Short «v6»)])
                (Let (SOME «v2»)
                   (App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [If (App (Test (Compare Lt) IntT) [Var (Short «v7»); Lit (IntLit 16)]) (Var (Short «v7»))
                            (Lit (IntLit 0))]; Lit (Word8 4w)])
                   (Let (SOME «v1»)
                      (App (Arith Add (WordT W64))
                         [Var (Short «v3»);
                          App (FromTo IntT (WordT W64))
                            [App (Arith Mul IntT)
                               [Lit (IntLit 18446744073709551615);
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»));
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
                                  (Lit (IntLit 10))
                                  (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Lit (IntLit 12))
                                     (Lit (IntLit 13)))]]])
                      (App ListAppend
                         [App ListAppend
                            [If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                      App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»));
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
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
                                              [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                               Lit (Word8 4w)]; Lit (Word8 248w)];
                                         Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]])
                               (If
                                  (Log Orelse (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                                     (App (Test (Compare Geq) IntT) [Var (Short «v7»); Lit (IntLit 16)]))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [Lit (Word8 72w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 61w);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v4»);
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                    Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                     Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «[]»)) []]]]]]]) (Con (SOME (Short «[]»)) []))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                                               Lit (Word8 4w)]; Lit (Word8 72w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 129w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                                     Lit (Word8 4w)]; Lit (Word8 248w)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v4»);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 16w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [Lit (Word64 255w);
                                                                          App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «[]»)) []]]]]]]])
                                     (Con (SOME (Short «[]»)) [])));
                             Con (SOME (Short «::»))
                               [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 133w); Con (SOME (Short «[]»)) []]]];
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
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
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]))))))) -/
def x64_enc_jumpcmp_notequal_imm_v : v :=
  Closure (merge_env x64Prog_env_5 (merge_env mipsProg_env_70 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Let (some (implode (lit "v4")))
          (App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 255)),
                              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                          Lit (Word64 (n2w 0))]]],
              Lit (Word8 (n2w 0))])
          (Let (some (implode (lit "v3")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v2")))
              (App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))])
                        (Ident («namespace».Short (implode (lit "v7")))) (Lit (IntLit (int_of_num 0)))],
                  Lit (Word8 (n2w 4))])
              (Let (some (implode (lit "v1")))
                (App (ast.Arith ast.Add (WordT W64))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    App (FromTo IntT (WordT W64))
                      [App (ast.Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 18446744073709551615)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744073709551488))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 127))]))
                              (Lit (IntLit (int_of_num 10)))
                              (If
                                (App (ast.Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13))))]]])
                (App ListAppend
                  [App ListAppend
                      [If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    Lit (Word64 (n2w 18446744073709551488))],
                                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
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
                                          Lit (Word8 (n2w 248))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (If
                            (Log Orelse
                              (App (ast.Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Test (Compare Geq) IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))]))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 72)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 61)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 255)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v5")))],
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
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Lit (Word64 (n2w 24))]],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 4))]],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 72))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 129)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 112)),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 248))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [Lit (Word64 (n2w 255)),
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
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
                                                                              App
                                                                                (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Lit (Word64 (n2w 24))]],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 133)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    If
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])])))))))

/- HOL4: x64Prog_env_6 = write «x64_enc_jumpcmp_notequal_imm» x64_enc_jumpcmp_notequal_imm_v x64Prog_env_5 -/
def x64Prog_env_6 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_notequal_imm")) x64_enc_jumpcmp_notequal_imm_v x64Prog_env_5

/- HOL4: x64_enc_jumpcmp_test_imm_v =
  Closure (merge_env x64Prog_env_6 (merge_env mipsProg_env_70 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v2»)
             (App (Arith Add (WordT W64))
                [App (FromTo IntT (WordT W64)) [Var (Short «v4»)];
                 App (FromTo IntT (WordT W64))
                   [App (Arith Mul IntT)
                      [Lit (IntLit 18446744073709551615);
                       If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)]) (Lit (IntLit 12)) (Lit (IntLit 13))]]])
             (Let (SOME «v1») (App (FromTo IntT (WordT W64)) [Var (Short «v3»)])
                (App ListAppend
                   [App ListAppend
                      [If
                         (Log Orelse (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
                            (App (Test (Compare Geq) IntT) [Var (Short «v5»); Lit (IntLit 16)]))
                         (If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [Lit (Word8 72w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 169w);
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
                            (Con (SOME (Short «[]»)) []))
                         (If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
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
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [If
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v5»); Lit (IntLit 16)])
                                                       (Var (Short «v5»)) (Lit (IntLit 0))]; Lit (Word8 4w)];
                                               Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 72w)];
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
                                                       (App (Test (Compare Lt) IntT) [Var (Short «v5»); Lit (IntLit 16)])
                                                       (Var (Short «v5»)) (Lit (IntLit 0))]; Lit (Word8 4w)]];
                                            Lit (Word8 4w)]; Lit (Word8 192w)];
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
                                                                   [Var (Short «v1»); Lit (Word64 24w)]];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]) (Con (SOME (Short «[]»)) []));
                       Con (SOME (Short «::»))
                         [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 132w); Con (SOME (Short «[]»)) []]]];
                    If
                      (Log Andalso
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                             Var (Short «v2»)])
                         (App Opapp
                            [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v2»)];
                             Lit (Word64 0x7FFFFFFFw)]))
                      (Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64)) [Lit (Word64 255w); Var (Short «v2»)];
                                      Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 255w);
                                            App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 8w)]];
                                         Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 16w)]];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v2»); Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]) (Con (SOME (Short «[]»)) [])]))))) -/
def x64_enc_jumpcmp_test_imm_v : v :=
  Closure (merge_env x64Prog_env_6 (merge_env mipsProg_env_70 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v2")))
          (App (ast.Arith ast.Add (WordT W64))
            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
              App (FromTo IntT (WordT W64))
                [App (ast.Arith ast.Mul IntT)
                    [Lit (IntLit (int_of_num 18446744073709551615)),
                      If
                        (App (ast.Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13)))]]])
          (Let (some (implode (lit "v1")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))])
            (App ListAppend
              [App ListAppend
                  [If
                      (Log Orelse
                        (App (ast.Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                        (App (ast.Test (Compare Geq) IntT)
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 16))]))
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
                              [Lit (Word8 (n2w 169)),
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
                        (Con (some («namespace».Short (implode (lit "[]")))) []))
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
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [If
                                                          (App (ast.Test (Compare Lt) IntT)
                                                            [Ident («namespace».Short (implode (lit "v5"))),
                                                              Lit (IntLit (int_of_num 16))])
                                                          (Ident («namespace».Short (implode (lit "v5"))))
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
                                                            [Ident («namespace».Short (implode (lit "v5"))),
                                                              Lit (IntLit (int_of_num 16))])
                                                          (Ident («namespace».Short (implode (lit "v5"))))
                                                          (Lit (IntLit (int_of_num 0)))],
                                                    Lit (Word8 (n2w 4))]],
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
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v1"))),
                                                                            Lit (Word64 (n2w 24))]],
                                                                    Lit (Word64 (n2w 0))]]],
                                                        Lit (Word8 (n2w 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                        (Con (some («namespace».Short (implode (lit "[]")))) [])),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 132)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                If
                  (Log Andalso
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Lit (Word64 (n2w 18446744071562067968))],
                        Ident («namespace».Short (implode (lit "v2")))])
                    (App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "arm8Prog"))
                                («namespace».Short (implode (lit "word_le_1")))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Lit (Word64 (n2w 2147483647))]))
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 255)), Ident («namespace».Short (implode (lit "v2")))],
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
                                                [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 8))]],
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
                                                    [Ident («namespace».Short (implode (lit "v2"))),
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
                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                          Lit (Word64 (n2w 24))]],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                  (Con (some («namespace».Short (implode (lit "[]")))) [])])))))

/- HOL4: x64Prog_env_7 = write «x64_enc_jumpcmp_test_imm» x64_enc_jumpcmp_test_imm_v x64Prog_env_6 -/
def x64Prog_env_7 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_test_imm")) x64_enc_jumpcmp_test_imm_v x64Prog_env_6

/- HOL4: x64_enc_jumpcmp_less_imm_v =
  Closure (merge_env x64Prog_env_7 (merge_env mipsProg_env_70 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Let (SOME «v4»)
             (App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 255w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 0w)]]];
                 Lit (Word8 0w)])
             (Let (SOME «v3») (App (FromTo IntT (WordT W64)) [Var (Short «v6»)])
                (Let (SOME «v2»)
                   (App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [If (App (Test (Compare Lt) IntT) [Var (Short «v7»); Lit (IntLit 16)]) (Var (Short «v7»))
                            (Lit (IntLit 0))]; Lit (Word8 4w)])
                   (Let (SOME «v1»)
                      (App (Arith Add (WordT W64))
                         [Var (Short «v3»);
                          App (FromTo IntT (WordT W64))
                            [App (Arith Mul IntT)
                               [Lit (IntLit 18446744073709551615);
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»));
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
                                  (Lit (IntLit 10))
                                  (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Lit (IntLit 12))
                                     (Lit (IntLit 13)))]]])
                      (App ListAppend
                         [App ListAppend
                            [If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                      App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»));
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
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
                                              [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                               Lit (Word8 4w)]; Lit (Word8 248w)];
                                         Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]])
                               (If
                                  (Log Orelse (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                                     (App (Test (Compare Geq) IntT) [Var (Short «v7»); Lit (IntLit 16)]))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [Lit (Word8 72w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 61w);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v4»);
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                    Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                     Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «[]»)) []]]]]]]) (Con (SOME (Short «[]»)) []))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                                               Lit (Word8 4w)]; Lit (Word8 72w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 129w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                                     Lit (Word8 4w)]; Lit (Word8 248w)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v4»);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 16w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [Lit (Word64 255w);
                                                                          App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «[]»)) []]]]]]]])
                                     (Con (SOME (Short «[]»)) [])));
                             Con (SOME (Short «::»))
                               [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 140w); Con (SOME (Short «[]»)) []]]];
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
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
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]))))))) -/
def x64_enc_jumpcmp_less_imm_v : v :=
  Closure (merge_env x64Prog_env_7 (merge_env mipsProg_env_70 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Let (some (implode (lit "v4")))
          (App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 255)),
                              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                          Lit (Word64 (n2w 0))]]],
              Lit (Word8 (n2w 0))])
          (Let (some (implode (lit "v3")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v2")))
              (App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))])
                        (Ident («namespace».Short (implode (lit "v7")))) (Lit (IntLit (int_of_num 0)))],
                  Lit (Word8 (n2w 4))])
              (Let (some (implode (lit "v1")))
                (App (ast.Arith ast.Add (WordT W64))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    App (FromTo IntT (WordT W64))
                      [App (ast.Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 18446744073709551615)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744073709551488))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 127))]))
                              (Lit (IntLit (int_of_num 10)))
                              (If
                                (App (ast.Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13))))]]])
                (App ListAppend
                  [App ListAppend
                      [If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    Lit (Word64 (n2w 18446744073709551488))],
                                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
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
                                          Lit (Word8 (n2w 248))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (If
                            (Log Orelse
                              (App (ast.Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Test (Compare Geq) IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))]))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 72)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 61)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 255)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v5")))],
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
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Lit (Word64 (n2w 24))]],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 4))]],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 72))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 129)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 112)),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 248))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [Lit (Word64 (n2w 255)),
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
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
                                                                              App
                                                                                (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Lit (Word64 (n2w 24))]],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 140)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    If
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])])))))))

/- HOL4: x64Prog_env_8 = write «x64_enc_jumpcmp_less_imm» x64_enc_jumpcmp_less_imm_v x64Prog_env_7 -/
def x64Prog_env_8 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_less_imm")) x64_enc_jumpcmp_less_imm_v x64Prog_env_7

/- HOL4: x64_enc_jumpcmp_lower_imm_v =
  Closure (merge_env x64Prog_env_8 (merge_env mipsProg_env_70 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Let (SOME «v4»)
             (App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 255w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 0w)]]];
                 Lit (Word8 0w)])
             (Let (SOME «v3») (App (FromTo IntT (WordT W64)) [Var (Short «v6»)])
                (Let (SOME «v2»)
                   (App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [If (App (Test (Compare Lt) IntT) [Var (Short «v7»); Lit (IntLit 16)]) (Var (Short «v7»))
                            (Lit (IntLit 0))]; Lit (Word8 4w)])
                   (Let (SOME «v1»)
                      (App (Arith Add (WordT W64))
                         [Var (Short «v3»);
                          App (FromTo IntT (WordT W64))
                            [App (Arith Mul IntT)
                               [Lit (IntLit 18446744073709551615);
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»));
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
                                  (Lit (IntLit 10))
                                  (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Lit (IntLit 12))
                                     (Lit (IntLit 13)))]]])
                      (App ListAppend
                         [App ListAppend
                            [If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                      App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»));
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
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
                                              [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                               Lit (Word8 4w)]; Lit (Word8 248w)];
                                         Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]])
                               (If
                                  (Log Orelse (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                                     (App (Test (Compare Geq) IntT) [Var (Short «v7»); Lit (IntLit 16)]))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [Lit (Word8 72w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 61w);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v4»);
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                    Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                     Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «[]»)) []]]]]]]) (Con (SOME (Short «[]»)) []))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                                               Lit (Word8 4w)]; Lit (Word8 72w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 129w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                                     Lit (Word8 4w)]; Lit (Word8 248w)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v4»);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 16w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [Lit (Word64 255w);
                                                                          App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «[]»)) []]]]]]]])
                                     (Con (SOME (Short «[]»)) [])));
                             Con (SOME (Short «::»))
                               [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 130w); Con (SOME (Short «[]»)) []]]];
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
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
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]))))))) -/
def x64_enc_jumpcmp_lower_imm_v : v :=
  Closure (merge_env x64Prog_env_8 (merge_env mipsProg_env_70 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Let (some (implode (lit "v4")))
          (App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 255)),
                              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                          Lit (Word64 (n2w 0))]]],
              Lit (Word8 (n2w 0))])
          (Let (some (implode (lit "v3")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v2")))
              (App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))])
                        (Ident («namespace».Short (implode (lit "v7")))) (Lit (IntLit (int_of_num 0)))],
                  Lit (Word8 (n2w 4))])
              (Let (some (implode (lit "v1")))
                (App (ast.Arith ast.Add (WordT W64))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    App (FromTo IntT (WordT W64))
                      [App (ast.Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 18446744073709551615)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744073709551488))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 127))]))
                              (Lit (IntLit (int_of_num 10)))
                              (If
                                (App (ast.Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13))))]]])
                (App ListAppend
                  [App ListAppend
                      [If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    Lit (Word64 (n2w 18446744073709551488))],
                                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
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
                                          Lit (Word8 (n2w 248))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (If
                            (Log Orelse
                              (App (ast.Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Test (Compare Geq) IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))]))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 72)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 61)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 255)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v5")))],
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
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Lit (Word64 (n2w 24))]],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 4))]],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 72))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 129)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 112)),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 248))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [Lit (Word64 (n2w 255)),
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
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
                                                                              App
                                                                                (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Lit (Word64 (n2w 24))]],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 130)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    If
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])])))))))

/- HOL4: x64Prog_env_9 = write «x64_enc_jumpcmp_lower_imm» x64_enc_jumpcmp_lower_imm_v x64Prog_env_8 -/
def x64Prog_env_9 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_lower_imm")) x64_enc_jumpcmp_lower_imm_v x64Prog_env_8

/- HOL4: x64_enc_jumpcmp_equal_imm_v =
  Closure (merge_env x64Prog_env_9 (merge_env mipsProg_env_70 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (Let (SOME «v4»)
             (App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 255w); App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 0w)]]];
                 Lit (Word8 0w)])
             (Let (SOME «v3») (App (FromTo IntT (WordT W64)) [Var (Short «v6»)])
                (Let (SOME «v2»)
                   (App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [If (App (Test (Compare Lt) IntT) [Var (Short «v7»); Lit (IntLit 16)]) (Var (Short «v7»))
                            (Lit (IntLit 0))]; Lit (Word8 4w)])
                   (Let (SOME «v1»)
                      (App (Arith Add (WordT W64))
                         [Var (Short «v3»);
                          App (FromTo IntT (WordT W64))
                            [App (Arith Mul IntT)
                               [Lit (IntLit 18446744073709551615);
                                If
                                  (Log Andalso
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «arm8Prog» (Short «word_le_1»));
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
                                  (Lit (IntLit 10))
                                  (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Lit (IntLit 12))
                                     (Lit (IntLit 13)))]]])
                      (App ListAppend
                         [App ListAppend
                            [If
                               (Log Andalso
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFFFF80w)];
                                      App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                  (App Opapp
                                     [App Opapp
                                        [Var (Long «arm8Prog» (Short «word_le_1»));
                                         App (FromTo IntT (WordT W64)) [Var (Short «v5»)]]; Lit (Word64 127w)]))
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
                                              [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                               Lit (Word8 4w)]; Lit (Word8 248w)];
                                         Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]])
                               (If
                                  (Log Orelse (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                                     (App (Test (Compare Geq) IntT) [Var (Short «v7»); Lit (IntLit 16)]))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [Lit (Word8 72w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 61w);
                                            Con (SOME (Short «::»))
                                              [Var (Short «v4»);
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 255w);
                                                                 App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                    Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                     Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «[]»)) []]]]]]]) (Con (SOME (Short «[]»)) []))
                                  (If
                                     (Log Andalso
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               Lit (Word64 0xFFFFFFFF80000000w)];
                                            App (FromTo IntT (WordT W64)) [Var (Short «v5»)]])
                                        (App Opapp
                                           [App Opapp
                                              [Var (Long «arm8Prog» (Short «word_le_1»));
                                               App (FromTo IntT (WordT W64)) [Var (Short «v5»)]];
                                            Lit (Word64 0x7FFFFFFFw)]))
                                     (Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [Lit (Word8 16w);
                                                  App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [Var (Short «v2»); Lit (Word8 7w)]; Lit (Word8 4w)]];
                                               Lit (Word8 4w)]; Lit (Word8 72w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 129w);
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v2»)];
                                                     Lit (Word8 4w)]; Lit (Word8 248w)];
                                               Con (SOME (Short «::»))
                                                 [Var (Short «v4»);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 255w);
                                                                    App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v5»)];
                                                                       Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                                                        Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [Lit (Word64 255w);
                                                                       App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v5»)]; Lit (Word64 16w)]];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [Lit (Word64 255w);
                                                                          App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v5»)]; Lit (Word64 24w)]];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «[]»)) []]]]]]]])
                                     (Con (SOME (Short «[]»)) [])));
                             Con (SOME (Short «::»))
                               [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 132w); Con (SOME (Short «[]»)) []]]];
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   Var (Short «v1»)])
                               (App Opapp
                                  [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Var (Short «v1»)];
                                   Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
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
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]))))))) -/
def x64_enc_jumpcmp_equal_imm_v : v :=
  Closure (merge_env x64Prog_env_9 (merge_env mipsProg_env_70 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (Let (some (implode (lit "v4")))
          (App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 255)),
                              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                          Lit (Word64 (n2w 0))]]],
              Lit (Word8 (n2w 0))])
          (Let (some (implode (lit "v3")))
            (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v2")))
              (App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))])
                        (Ident («namespace».Short (implode (lit "v7")))) (Lit (IntLit (int_of_num 0)))],
                  Lit (Word8 (n2w 4))])
              (Let (some (implode (lit "v1")))
                (App (ast.Arith ast.Add (WordT W64))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    App (FromTo IntT (WordT W64))
                      [App (ast.Arith ast.Mul IntT)
                          [Lit (IntLit (int_of_num 18446744073709551615)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744073709551488))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 127))]))
                              (Lit (IntLit (int_of_num 10)))
                              (If
                                (App (ast.Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 12))) (Lit (IntLit (int_of_num 13))))]]])
                (App ListAppend
                  [App ListAppend
                      [If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    Lit (Word64 (n2w 18446744073709551488))],
                                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "arm8Prog"))
                                        («namespace».Short (implode (lit "word_le_1")))),
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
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
                                          Lit (Word8 (n2w 248))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (If
                            (Log Orelse
                              (App (ast.Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                              (App (ast.Test (Compare Geq) IntT)
                                [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 16))]))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 72)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 61)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v4"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.And (WordT W64))
                                                                [Lit (Word64 (n2w 255)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v5")))],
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
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
                                                                              Lit (Word64 (n2w 24))]],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))
                            (If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                        [App (ast.Arith ast.And (WordT W8))
                                            [Lit (Word8 (n2w 16)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v2"))),
                                                      Lit (Word8 (n2w 7))],
                                                  Lit (Word8 (n2w 4))]],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 72))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 129)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [App (ast.Arith ast.And (WordT W8))
                                                    [Lit (Word8 (n2w 112)),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 248))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [Lit (Word64 (n2w 255)),
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v5")))],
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
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v5")))],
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
                                                                              App
                                                                                (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v5")))],
                                                                                  Lit (Word64 (n2w 24))]],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) []))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 15)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 132)), Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    If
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Con (some («namespace».Short (implode (lit "[]")))) [])])))))))

/- HOL4: x64Prog_env_10 = write «x64_enc_jumpcmp_equal_imm» x64_enc_jumpcmp_equal_imm_v x64Prog_env_9 -/
def x64Prog_env_10 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_equal_imm")) x64_enc_jumpcmp_equal_imm_v x64Prog_env_9

/- HOL4: x64_enc_jumpcmp_nottest_reg_v =
  Closure (merge_env x64Prog_env_10 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 133w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 133w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_nottest_reg_v : v :=
  Closure (merge_env x64Prog_env_10 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 133)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 133)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_11 = write «x64_enc_jumpcmp_nottest_reg» x64_enc_jumpcmp_nottest_reg_v x64Prog_env_10 -/
def x64Prog_env_11 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_nottest_reg")) x64_enc_jumpcmp_nottest_reg_v x64Prog_env_10

/- HOL4: x64_enc_jumpcmp_notless_reg_v =
  Closure (merge_env x64Prog_env_11 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 57w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 141w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_notless_reg_v : v :=
  Closure (merge_env x64Prog_env_11 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 57)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 141)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_12 = write «x64_enc_jumpcmp_notless_reg» x64_enc_jumpcmp_notless_reg_v x64Prog_env_11 -/
def x64Prog_env_12 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_notless_reg")) x64_enc_jumpcmp_notless_reg_v x64Prog_env_11

/- HOL4: x64_enc_jumpcmp_notlower_reg_v =
  Closure (merge_env x64Prog_env_12 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 57w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 131w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_notlower_reg_v : v :=
  Closure (merge_env x64Prog_env_12 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 57)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 131)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_13 = write «x64_enc_jumpcmp_notlower_reg» x64_enc_jumpcmp_notlower_reg_v x64Prog_env_12 -/
def x64Prog_env_13 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_notlower_reg")) x64_enc_jumpcmp_notlower_reg_v x64Prog_env_12

/- HOL4: x64_enc_jumpcmp_notequal_reg_v =
  Closure (merge_env x64Prog_env_13 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 57w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 133w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_notequal_reg_v : v :=
  Closure (merge_env x64Prog_env_13 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 57)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 133)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_14 = write «x64_enc_jumpcmp_notequal_reg» x64_enc_jumpcmp_notequal_reg_v x64Prog_env_13 -/
def x64Prog_env_14 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_notequal_reg")) x64_enc_jumpcmp_notequal_reg_v x64Prog_env_13

/- HOL4: x64_enc_jumpcmp_test_reg_v =
  Closure (merge_env x64Prog_env_14 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 133w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 132w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_test_reg_v : v :=
  Closure (merge_env x64Prog_env_14 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 133)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 132)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_15 = write «x64_enc_jumpcmp_test_reg» x64_enc_jumpcmp_test_reg_v x64Prog_env_14 -/
def x64Prog_env_15 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_test_reg")) x64_enc_jumpcmp_test_reg_v x64Prog_env_14

/- HOL4: x64_enc_jumpcmp_less_reg_v =
  Closure (merge_env x64Prog_env_15 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 57w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 140w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_less_reg_v : v :=
  Closure (merge_env x64Prog_env_15 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 57)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 140)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_16 = write «x64_enc_jumpcmp_less_reg» x64_enc_jumpcmp_less_reg_v x64Prog_env_15 -/
def x64Prog_env_16 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_less_reg")) x64_enc_jumpcmp_less_reg_v x64Prog_env_15

/- HOL4: x64_enc_jumpcmp_lower_reg_v =
  Closure (merge_env x64Prog_env_16 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 57w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 130w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_lower_reg_v : v :=
  Closure (merge_env x64Prog_env_16 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 57)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 130)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_17 = write «x64_enc_jumpcmp_lower_reg» x64_enc_jumpcmp_lower_reg_v x64Prog_env_16 -/
def x64Prog_env_17 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_lower_reg")) x64_enc_jumpcmp_lower_reg_v x64Prog_env_16

/- HOL4: x64_enc_jumpcmp_equal_reg_v =
  Closure (merge_env x64Prog_env_17 (merge_env mipsProg_env_70 init_env)) «v3»
    (Fun «v1»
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)];
                 App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 16w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                                Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 2w)]; Lit (Word8 72w)]];
              Con (SOME (Short «::»))
                [Lit (Word8 57w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [Lit (Word8 112w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Lit (IntLit 16)])
                                     (Var (Short «v3»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                       App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [Lit (Word8 112w);
                                   App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                           (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 192w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 15w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 132w);
                          If
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                                   App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFF7w)]])
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «arm8Prog» (Short «word_le_1»));
                                      App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0x7FFFFFFFw)]))
                            (Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 255w);
                                               App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF7w)]]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 255w);
                                                  App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 8w)]];
                                               Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 255w);
                                                     App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 16w)]];
                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 255w);
                                                        App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF7w)]; Lit (Word64 24w)]];
                                                     Lit (Word64 0w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]])
                            (Con (SOME (Short «[]»)) [])]]]]]))) -/
def x64_enc_jumpcmp_equal_reg_v : v :=
  Closure (merge_env x64Prog_env_17 (merge_env mipsProg_env_70 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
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
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Lit (IntLit (int_of_num 16))])
                                          (Ident («namespace».Short (implode (lit "v3"))))
                                          (Lit (IntLit (int_of_num 0)))],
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
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 16))])
                                                  (Ident («namespace».Short (implode (lit "v1"))))
                                                  (Lit (IntLit (int_of_num 0)))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 7))],
                                    Lit (Word8 (n2w 4))]],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 2))],
                    Lit (Word8 (n2w 72))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 57)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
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
                        App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 192))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 15)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 132)),
                            If
                              (Log Andalso
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        Lit (Word64 (n2w 18446744071562067968))],
                                    App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 18446744073709551607))]])
                                (App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "arm8Prog"))
                                            («namespace».Short (implode (lit "word_le_1")))),
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v2")))],
                                            Lit (Word64 (n2w 18446744073709551607))]],
                                    Lit (Word64 (n2w 2147483647))]))
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 255)),
                                                      App (ast.Arith ast.Add (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word64 (n2w 18446744073709551607))]],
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
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 18446744073709551607))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 18446744073709551607))],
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
                                                                    [App (ast.Arith ast.Add (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 18446744073709551607))],
                                                                      Lit (Word64 (n2w 24))]],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                              (Con (some («namespace».Short (implode (lit "[]")))) [])]]]]])))

/- HOL4: x64Prog_env_18 = write «x64_enc_jumpcmp_equal_reg» x64_enc_jumpcmp_equal_reg_v x64Prog_env_17 -/
def x64Prog_env_18 : sem_env v :=
  write (implode (lit "x64_enc_jumpcmp_equal_reg")) x64_enc_jumpcmp_equal_reg_v x64Prog_env_17

/- HOL4: x64_enc_jump_v =
  Closure (merge_env x64Prog_env_18 (merge_env mipsProg_env_70 init_env)) «v1»
    (Con (SOME (Short «::»))
       [Lit (Word8 233w);
        If
          (Log Andalso
             (App Opapp
                [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFF80000000w)];
                 App (Arith Add (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0xFFFFFFFFFFFFFFFBw)]])
             (App Opapp
                [App Opapp
                   [Var (Long «arm8Prog» (Short «word_le_1»));
                    App (Arith Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0xFFFFFFFFFFFFFFFBw)]];
                 Lit (Word64 0x7FFFFFFFw)]))
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 255w);
                             App (Arith Add (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0xFFFFFFFFFFFFFFFBw)]];
                          Lit (Word64 0w)]]]; Lit (Word8 0w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 255w);
                                App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFBw)]; Lit (Word64 8w)]]; Lit (Word64 0w)]]];
                    Lit (Word8 0w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 255w);
                                   App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFBw)]; Lit (Word64 16w)]]; Lit (Word64 0w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 255w);
                                      App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFBw)]; Lit (Word64 24w)]]; Lit (Word64 0w)]]];
                          Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]) (Con (SOME (Short «[]»)) [])]) -/
def x64_enc_jump_v : v :=
  Closure (merge_env x64Prog_env_18 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [Lit (Word8 (n2w 233)),
        If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744071562067968))],
                App (ast.Arith ast.Add (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 18446744073709551611))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                        Lit (Word64 (n2w 18446744073709551611))]],
                Lit (Word64 (n2w 2147483647))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 255)),
                                  App (ast.Arith ast.Add (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                      Lit (Word64 (n2w 18446744073709551611))]],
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
                                        [App (ast.Arith ast.Add (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 18446744073709551611))],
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
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 18446744073709551611))],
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
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 18446744073709551611))],
                                                  Lit (Word64 (n2w 24))]],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (Con (some («namespace».Short (implode (lit "[]")))) [])])

/- HOL4: x64Prog_env_19 = write «x64_enc_jump» x64_enc_jump_v x64Prog_env_18 -/
def x64Prog_env_19 : sem_env v := write (implode (lit "x64_enc_jump")) x64_enc_jump_v x64Prog_env_18

/- HOL4: x64_enc_jumpreg_v =
  Closure (merge_env x64Prog_env_19 (merge_env mipsProg_env_70 init_env)) «v1»
    (App ListAppend
       [If
          (App (Test Equal (WordT W8))
             [App (Arith And (WordT W8))
                [Lit (Word8 16w);
                 App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)]) (Var (Short «v1»))
                               (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)]; Lit (Word8 4w)]]; Lit (Word8 0w)])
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
                                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 16)])
                                     (Var (Short «v1»)) (Lit (IntLit 0))]; Lit (Word8 4w)]; Lit (Word8 7w)];
                          Lit (Word8 4w)]]; Lit (Word8 4w)]; Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]);
        Con (SOME (Short «::»))
          [Lit (Word8 255w);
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
def x64_enc_jumpreg_v : v :=
  Closure (merge_env x64Prog_env_19 (merge_env mipsProg_env_70 init_env)) (implode (lit "v1"))
    (App ListAppend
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
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                                    (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 0)))],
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
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 255)),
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

/- HOL4: x64Prog_env_20 = write «x64_enc_jumpreg» x64_enc_jumpreg_v x64Prog_env_19 -/
def x64Prog_env_20 : sem_env v := write (implode (lit "x64_enc_jumpreg")) x64_enc_jumpreg_v x64Prog_env_19

/- HOL4: x64_enc_mem_store_v =
  Closure (merge_env x64Prog_env_20 (merge_env mipsProg_env_70 init_env)) «v10»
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
                            Con (SOME (Short «::»))
                              [App (Arith Or (WordT W8))
                                 [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v4»); Lit (Word8 4w)];
                                  Lit (Word8 72w)]; Con (SOME (Short «::»)) [Lit (Word8 137w); Var (Short «v3»)]])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_store_v : v :=
  Closure (merge_env x64Prog_env_20 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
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
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v4"))), Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 72))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 137)), Ident («namespace».Short (implode (lit "v3")))]])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_21 = write «x64_enc_mem_store» x64_enc_mem_store_v x64Prog_env_20 -/
def x64Prog_env_21 : sem_env v := write (implode (lit "x64_enc_mem_store")) x64_enc_mem_store_v x64Prog_env_20

/- HOL4: x64_enc_mem_store8_v =
  Closure (merge_env x64Prog_env_21 (merge_env mipsProg_env_70 init_env)) «v10»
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
                                    (Log Andalso (App (Test (Compare Lt) IntT) [Lit (IntLit 3); Var (Short «v10»)])
                                       (App Equality
                                          [If (App (Test Equal (WordT W8)) [Var (Short «v4»); Lit (Word8 0w)])
                                             (Con (SOME (Short «[]»)) [])
                                             (Con (SOME (Short «::»))
                                                [App (Arith Or (WordT W8))
                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                      [Var (Short «v4»); Lit (Word8 4w)]; Lit (Word8 64w)];
                                                 Con (SOME (Short «[]»)) []]); Con (SOME (Short «[]»)) []]))
                                    (Con (SOME (Short «::»)) [Lit (Word8 64w); Con (SOME (Short «[]»)) []])
                                    (If (App (Test Equal (WordT W8)) [Var (Short «v4»); Lit (Word8 0w)])
                                       (Con (SOME (Short «[]»)) [])
                                       (Con (SOME (Short «::»))
                                          [App (Arith Or (WordT W8))
                                             [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v4»); Lit (Word8 4w)];
                                              Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]));
                                  Con (SOME (Short «::»)) [Lit (Word8 136w); Con (SOME (Short «[]»)) []]];
                               Var (Short «v3»)])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_store8_v : v :=
  Closure (merge_env x64Prog_env_21 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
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
                                    (Log Andalso
                                      (App (ast.Test (Compare Lt) IntT)
                                        [Lit (IntLit (int_of_num 3)), Ident («namespace».Short (implode (lit "v10")))])
                                      (App Equality
                                        [If
                                            (App (ast.Test ast.Equal (WordT W8))
                                              [Ident («namespace».Short (implode (lit "v4"))), Lit (Word8 (n2w 0))])
                                            (Con (some («namespace».Short (implode (lit "[]")))) [])
                                            (Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [Ident («namespace».Short (implode (lit "v4"))),
                                                        Lit (Word8 (n2w 4))],
                                                    Lit (Word8 (n2w 64))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]))
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 64)), Con (some («namespace».Short (implode (lit "[]")))) []])
                                    (If
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [Ident («namespace».Short (implode (lit "v4"))), Lit (Word8 (n2w 0))])
                                      (Con (some («namespace».Short (implode (lit "[]")))) [])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [App (ast.Arith ast.Or (WordT W8))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v4"))), Lit (Word8 (n2w 4))],
                                              Lit (Word8 (n2w 64))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []])),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 136)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v3")))])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_22 = write «x64_enc_mem_store8» x64_enc_mem_store8_v x64Prog_env_21 -/
def x64Prog_env_22 : sem_env v :=
  write (implode (lit "x64_enc_mem_store8")) x64_enc_mem_store8_v x64Prog_env_21

/- HOL4: x64_enc_mem_store16_v =
  Closure (merge_env x64Prog_env_22 (merge_env mipsProg_env_70 init_env)) «v10»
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
                            Con (SOME (Short «::»))
                              [Lit (Word8 102w);
                               App ListAppend
                                 [App ListAppend
                                    [If
                                       (App (Test Equal (WordT W8))
                                          [App (Arith And (WordT W8)) [Lit (Word8 112w); Var (Short «v4»)];
                                           Lit (Word8 0w)]) (Con (SOME (Short «[]»)) [])
                                       (Con (SOME (Short «::»))
                                          [App (Arith Or (WordT W8))
                                             [App (Arith And (WordT W8))
                                                [Lit (Word8 7w);
                                                 App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v4»); Lit (Word8 4w)]];
                                              Lit (Word8 64w)]; Con (SOME (Short «[]»)) []]);
                                     Con (SOME (Short «::»)) [Lit (Word8 137w); Con (SOME (Short «[]»)) []]];
                                  Var (Short «v3»)]])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_store16_v : v :=
  Closure (merge_env x64Prog_env_22 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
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
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 102)),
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
                                        [Lit (Word8 (n2w 137)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Ident («namespace».Short (implode (lit "v3")))]])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_23 = write «x64_enc_mem_store16» x64_enc_mem_store16_v x64Prog_env_22 -/
def x64Prog_env_23 : sem_env v :=
  write (implode (lit "x64_enc_mem_store16")) x64_enc_mem_store16_v x64Prog_env_22

/- HOL4: x64_enc_mem_store32_v =
  Closure (merge_env x64Prog_env_23 (merge_env mipsProg_env_70 init_env)) «v10»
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
                                  Con (SOME (Short «::»)) [Lit (Word8 137w); Con (SOME (Short «[]»)) []]];
                               Var (Short «v3»)])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_store32_v : v :=
  Closure (merge_env x64Prog_env_23 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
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
                                    [Lit (Word8 (n2w 137)), Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Ident («namespace».Short (implode (lit "v3")))])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_24 = write «x64_enc_mem_store32» x64_enc_mem_store32_v x64Prog_env_23 -/
def x64Prog_env_24 : sem_env v :=
  write (implode (lit "x64_enc_mem_store32")) x64_enc_mem_store32_v x64Prog_env_23

/- HOL4: x64_enc_mem_load_v =
  Closure (merge_env x64Prog_env_24 (merge_env mipsProg_env_70 init_env)) «v10»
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
                            Con (SOME (Short «::»))
                              [App (Arith Or (WordT W8))
                                 [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v4»); Lit (Word8 4w)];
                                  Lit (Word8 72w)]; Con (SOME (Short «::»)) [Lit (Word8 139w); Var (Short «v3»)]])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_load_v : v :=
  Closure (merge_env x64Prog_env_24 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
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
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v4"))), Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 72))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 139)), Ident («namespace».Short (implode (lit "v3")))]])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_25 = write «x64_enc_mem_load» x64_enc_mem_load_v x64Prog_env_24 -/
def x64Prog_env_25 : sem_env v := write (implode (lit "x64_enc_mem_load")) x64_enc_mem_load_v x64Prog_env_24

/- HOL4: x64_enc_mem_load8_v =
  Closure (merge_env x64Prog_env_25 (merge_env mipsProg_env_70 init_env)) «v10»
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
                            Con (SOME (Short «::»))
                              [App (Arith Or (WordT W8))
                                 [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v4»); Lit (Word8 4w)];
                                  Lit (Word8 72w)];
                               Con (SOME (Short «::»))
                                 [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 182w); Var (Short «v3»)]]])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_load8_v : v :=
  Closure (merge_env x64Prog_env_25 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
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
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v4"))), Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 72))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 15)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 182)), Ident («namespace».Short (implode (lit "v3")))]]])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_26 = write «x64_enc_mem_load8» x64_enc_mem_load8_v x64Prog_env_25 -/
def x64Prog_env_26 : sem_env v := write (implode (lit "x64_enc_mem_load8")) x64_enc_mem_load8_v x64Prog_env_25

/- HOL4: x64_enc_mem_load16_v =
  Closure (merge_env x64Prog_env_26 (merge_env mipsProg_env_70 init_env)) «v10»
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
                            Con (SOME (Short «::»))
                              [App (Arith Or (WordT W8))
                                 [App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v4»); Lit (Word8 4w)];
                                  Lit (Word8 72w)];
                               Con (SOME (Short «::»))
                                 [Lit (Word8 15w); Con (SOME (Short «::»)) [Lit (Word8 183w); Var (Short «v3»)]]])])])
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                     Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v6»)])]))))) -/
def x64_enc_mem_load16_v : v :=
  Closure (merge_env x64Prog_env_26 (merge_env mipsProg_env_70 init_env)) (implode (lit "v10"))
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
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v4"))), Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 72))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 15)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 183)), Ident («namespace».Short (implode (lit "v3")))]]])])])
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: x64Prog_env_27 = write «x64_enc_mem_load16» x64_enc_mem_load16_v x64Prog_env_26 -/
def x64Prog_env_27 : sem_env v :=
  write (implode (lit "x64_enc_mem_load16")) x64_enc_mem_load16_v x64Prog_env_26

end x64Prog
