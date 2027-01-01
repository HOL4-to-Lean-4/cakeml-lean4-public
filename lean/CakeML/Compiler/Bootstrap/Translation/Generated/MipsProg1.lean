import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.MipsProg
import CakeML.Compiler.Bootstrap.Translation.RiscvProg
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Mips.MipsTarget
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.CvTranslator.CvNested
import CakeML.L3MachineCode.Mips.Model.Mips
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
import CakeML.Compiler.Bootstrap.Translation.Generated.RiscvProg4
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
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

/- HOL4: mips_enc_const_v =
  Closure (merge_env empty_env (merge_env riscvProg_env_56 init_env)) «v2»
    (Fun «v1»
       (If
          (Log Andalso
             (App (Test Equal (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith And (WordT W64))
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)]; Lit (Word64 0xFFFFFFFFw)];
                    Lit (Word64 32w)]; Lit (Word64 0w)])
             (App (Test Equal (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith And (WordT W64))
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)]; Lit (Word64 65535w)];
                    Lit (Word64 48w)]; Lit (Word64 0w)]))
          (Con (SOME (Short «::»))
             [Lit (Word8 52w);
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                          Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «[]»)) []]]]])
          (If
             (Log Andalso
                (App (Test Equal (WordT W64))
                   [App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith And (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                          Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]; Lit (Word64 0xFFFFFFFF00000000w)])
                (Log Andalso
                   (App (Test Equal (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                             Lit (Word64 65535w)]; Lit (Word64 48w)]; Lit (Word64 0xFFFF000000000000w)])
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0x8000000000000000w);
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                   Lit (Word64 65535w)]; Lit (Word64 48w)]]; Lit (Word64 0w)]])))
             (Con (SOME (Short «::»))
                [Lit (Word8 36w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «[]»)) []]]]])
             (If
                (Log Orelse
                   (Log Andalso
                      (App (Test Equal (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]; Lit (Word64 0w)])
                      (App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0x8000000000000000w);
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                                   Lit (Word64 65535w)]; Lit (Word64 48w)]]; Lit (Word64 0w)]))
                   (Log Andalso
                      (App (Test Equal (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]; Lit (Word64 0xFFFFFFFF00000000w)])
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0x8000000000000000w);
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                                      Lit (Word64 65535w)]; Lit (Word64 48w)]]; Lit (Word64 0w)]])))
                (If
                   (Log Andalso
                      (App (Test Equal (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]; Lit (Word64 0xFFFFFFFF00000000w)])
                      (Log Andalso
                         (App (Test Equal (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                                   Lit (Word64 65535w)]; Lit (Word64 48w)]; Lit (Word64 0xFFFF000000000000w)])
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0x8000000000000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                         Lit (Word64 65535w)]; Lit (Word64 48w)]]; Lit (Word64 0w)]])))
                   (Con (SOME (Short «::»))
                      [Lit (Word8 36w);
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                               Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «[]»)) []]]]])
                   (Con (SOME (Short «::»))
                      [Lit (Word8 60w);
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 24w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                                               Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [Lit (Word8 3w);
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                     Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                                      Lit (Word8 56w)];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                         App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                     Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                                            Lit (Word8 3w)]];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 8w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                              Lit (Word64 0w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]]]))
                (Con (SOME (Short «::»))
                   [Lit (Word8 60w);
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 56w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 48w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [Lit (Word8 3w);
                                      App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                  Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                                   Lit (Word8 52w)];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                           Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                      App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 40w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 32w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]; Lit (Word8 3w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                              Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 56w);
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
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 6w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 52w)];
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
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 56w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 5w)]];
                                                              App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 248w)]; Lit (Word8 3w)]];
                                                           Con (SOME (Short «::»))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                   [App (FromTo (WordT W64) IntT)
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v1»)]; Lit (Word64 24w)];
                                                                             Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                                                 Lit (Word8 0w)];
                                                              Con (SOME (Short «::»))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8))
                                                                      [App (FromTo (WordT W64) IntT)
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v1»)];
                                                                                   Lit (Word64 16w)]; Lit (Word64 255w)];
                                                                             Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Word8 0w);
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v2»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 248w)];
                                                                          Lit (Word8 3w)];
                                                                       Con (SOME (Short «::»))
                                                                         [App (Arith Or (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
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
                                                                                                 [Var (Short «v2»)];
                                                                                               Lit (Word8 3w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 4w)];
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 56w);
                                                                             Con (SOME (Short «::»))
                                                                               [App (Arith Or (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [Lit (Word8 3w);
                                                                                      App (Arith (Shift Lsr) (WordT W8))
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
                                                                                                       [Var (Short «v2»)];
                                                                                                     Lit (Word8 3w)];
                                                                                                  Lit (Word8 6w)];
                                                                                               Lit (Word8 3w)];
                                                                                            Lit (Word8 24w)];
                                                                                         Lit (Word8 3w)]];
                                                                                   Lit (Word8 52w)];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith Or (WordT W8))
                                                                                     [App (Arith And (WordT W8))
                                                                                        [Lit (Word8 224w);
                                                                                         App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App
                                                                                              (Arith (Shift Lsr)
                                                                                                 (WordT W8))
                                                                                              [App
                                                                                                 (Arith And (WordT W8))
                                                                                                 [App
                                                                                                    (Arith (Shift Lsl)
                                                                                                       (WordT W8))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsr)
                                                                                                          (WordT W8))
                                                                                                       [App
                                                                                                          (Arith
                                                                                                             (Shift Lsl)
                                                                                                             (WordT W8))
                                                                                                          [App
                                                                                                             (FromTo
                                                                                                                IntT
                                                                                                                (WordT
                                                                                                                   W8))
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «v2»)];
                                                                                                           Lit
                                                                                                             (Word8 3w)];
                                                                                                        Lit (Word8 3w)];
                                                                                                     Lit (Word8 3w)];
                                                                                                  Lit (Word8 56w)];
                                                                                               Lit (Word8 3w)];
                                                                                            Lit (Word8 5w)]];
                                                                                      App (Arith (Shift Lsr) (WordT W8))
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
                                                                                                       [Var (Short «v2»)];
                                                                                                     Lit (Word8 3w)];
                                                                                                  Lit (Word8 3w)];
                                                                                               Lit (Word8 3w)];
                                                                                            Lit (Word8 248w)];
                                                                                         Lit (Word8 3w)]];
                                                                                   Con (SOME (Short «::»))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [App
                                                                                              (FromTo (WordT W64) IntT)
                                                                                              [App
                                                                                                 (Arith (Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                 [App
                                                                                                    (Arith And
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith
                                                                                                          (Shift Lsr)
                                                                                                          (WordT W64))
                                                                                                       [App
                                                                                                          (FromTo IntT
                                                                                                             (WordT W64))
                                                                                                          [Var
                                                                                                             (Short «v1»)];
                                                                                                        Lit (Word64 8w)];
                                                                                                     Lit (Word64 255w)];
                                                                                                  Lit (Word64 0w)]]];
                                                                                         Lit (Word8 0w)];
                                                                                      Con (SOME (Short «::»))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [App
                                                                                                 (FromTo (WordT W64)
                                                                                                    IntT)
                                                                                                 [App
                                                                                                    (Arith (Shift Lsr)
                                                                                                       (WordT W64))
                                                                                                    [App
                                                                                                       (Arith And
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
                                                                                                             [Var
                                                                                                                (Short
                                                                                                                   «v1»)];
                                                                                                           Lit
                                                                                                             (Word64 0w)];
                                                                                                        Lit
                                                                                                          (Word64 255w)];
                                                                                                     Lit (Word64 0w)]]];
                                                                                            Lit (Word8 0w)];
                                                                                         Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]]))))) -/
def mips_enc_const_v : v :=
  Closure (merge_env empty_env (merge_env riscvProg_env_56 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If
        (Log Andalso
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (ast.Arith ast.And (WordT W64))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                          Lit (Word64 (n2w 32))],
                      Lit (Word64 (n2w 4294967295))],
                  Lit (Word64 (n2w 32))],
              Lit (Word64 (n2w 0))])
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (ast.Arith ast.And (WordT W64))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                          Lit (Word64 (n2w 16))],
                      Lit (Word64 (n2w 65535))],
                  Lit (Word64 (n2w 48))],
              Lit (Word64 (n2w 0))]))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 52)),
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 248))],
                    Lit (Word8 (n2w 3))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])
        (If
          (Log Andalso
            (App (ast.Test ast.Equal (WordT W64))
              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 4294967295))],
                    Lit (Word64 (n2w 32))],
                Lit (Word64 (n2w 18446744069414584320))])
            (Log Andalso
              (App (ast.Test ast.Equal (WordT W64))
                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                              Lit (Word64 (n2w 16))],
                          Lit (Word64 (n2w 65535))],
                      Lit (Word64 (n2w 48))],
                  Lit (Word64 (n2w 18446462598732840960))])
              (App (ast.Arith ast.Not BoolT)
                [App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [Lit (Word64 (n2w 9223372036854775808)),
                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                      Lit (Word64 (n2w 0))],
                                  Lit (Word64 (n2w 65535))],
                              Lit (Word64 (n2w 48))]],
                      Lit (Word64 (n2w 0))]])))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 36)),
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 3))],
                          Lit (Word8 (n2w 248))],
                      Lit (Word8 (n2w 3))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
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
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 0))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (If
            (Log Orelse
              (Log Andalso
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 4294967295))],
                        Lit (Word64 (n2w 32))],
                    Lit (Word64 (n2w 0))])
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [Lit (Word64 (n2w 9223372036854775808)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (Word64 (n2w 16))],
                                Lit (Word64 (n2w 65535))],
                            Lit (Word64 (n2w 48))]],
                    Lit (Word64 (n2w 0))]))
              (Log Andalso
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 4294967295))],
                        Lit (Word64 (n2w 32))],
                    Lit (Word64 (n2w 18446744069414584320))])
                (App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 9223372036854775808)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word64 (n2w 16))],
                                    Lit (Word64 (n2w 65535))],
                                Lit (Word64 (n2w 48))]],
                        Lit (Word64 (n2w 0))]])))
            (If
              (Log Andalso
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 4294967295))],
                        Lit (Word64 (n2w 32))],
                    Lit (Word64 (n2w 18446744069414584320))])
                (Log Andalso
                  (App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word64 (n2w 16))],
                              Lit (Word64 (n2w 65535))],
                          Lit (Word64 (n2w 48))],
                      Lit (Word64 (n2w 18446462598732840960))])
                  (App (ast.Arith ast.Not BoolT)
                    [App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 9223372036854775808)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word64 (n2w 0))],
                                      Lit (Word64 (n2w 65535))],
                                  Lit (Word64 (n2w 48))]],
                          Lit (Word64 (n2w 0))]])))
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 36)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 248))],
                          Lit (Word8 (n2w 3))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 0))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 60)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 248))],
                          Lit (Word8 (n2w 3))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 24))],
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
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 16))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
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
                                                                [Ident («namespace».Short (implode (lit "v2")))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 6))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 24))],
                                              Lit (Word8 (n2w 3))]],
                                      Lit (Word8 (n2w 56))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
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
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v2")))],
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
                                                                    [Ident («namespace».Short (implode (lit "v1")))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (Word64 (n2w 0))],
                                                                  Lit (Word64 (n2w 255))],
                                                              Lit (Word64 (n2w 0))]]],
                                                  Lit (Word8 (n2w 0))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 60)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 248))],
                        Lit (Word8 (n2w 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 56))],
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
                                                      [Ident («namespace».Short (implode (lit "v1")))],
                                                    Lit (Word64 (n2w 48))],
                                                Lit (Word64 (n2w 255))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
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
                                                              [Ident («namespace».Short (implode (lit "v2")))],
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
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v2")))],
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
                                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                                Lit (Word64 (n2w 40))],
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
                                                                      [Ident («namespace».Short (implode (lit "v1")))],
                                                                    Lit (Word64 (n2w 32))],
                                                                Lit (Word64 (n2w 255))],
                                                            Lit (Word64 (n2w 0))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 248))],
                                                        Lit (Word8 (n2w 3))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App (ast.Arith ast.Or (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v2")))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 3))],
                                                                            Lit (Word8 (n2w 3))],
                                                                        Lit (Word8 (n2w 248))],
                                                                    Lit (Word8 (n2w 3))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 4))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 56)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                  [App (ast.Arith ast.And (WordT W8))
                                                                      [Lit (Word8 (n2w 3)),
                                                                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith ast.And (WordT W8))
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
                                                                                                      (lit "v2")))],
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
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                                                                                                "v2")))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 56))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 5))]],
                                                                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [App (ast.Arith ast.And (WordT W8))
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
                                                                                                      (lit "v2")))],
                                                                                            Lit (Word8 (n2w 3))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Lit (Word8 (n2w 3))],
                                                                                Lit (Word8 (n2w 248))],
                                                                            Lit (Word8 (n2w 3))]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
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
                                                                                              (ast.Arith (ast.Shift Lsr)
                                                                                                (WordT W64))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W64))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v1")))],
                                                                                                Lit (Word64 (n2w 24))],
                                                                                            Lit (Word64 (n2w 255))],
                                                                                        Lit (Word64 (n2w 0))]]],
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
                                                                                                    (ast.Shift Lsr)
                                                                                                    (WordT W64))
                                                                                                  [App
                                                                                                      (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v1")))],
                                                                                                    Lit
                                                                                                      (Word64
                                                                                                        (n2w 16))],
                                                                                                Lit (Word64 (n2w 255))],
                                                                                            Lit (Word64 (n2w 0))]]],
                                                                                Lit (Word8 (n2w 0))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Lit (Word8 (n2w 0)),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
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
                                                                                                                    "v2")))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 3))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 248))],
                                                                                        Lit (Word8 (n2w 3))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [App (ast.Arith ast.Or (WordT W8))
                                                                                          [App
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
                                                                                                                                "v2")))],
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
                                                                                                            (n2w 248))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 4))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (Word8 (n2w 56)),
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
                                                                                                            (n2w 3)),
                                                                                                        App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
                                                                                                            (WordT W8))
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
                                                                                                                                        "v2")))],
                                                                                                                            Lit
                                                                                                                              (Word8
                                                                                                                                (n2w
                                                                                                                                  3))],
                                                                                                                        Lit
                                                                                                                          (Word8
                                                                                                                            (n2w
                                                                                                                              6))],
                                                                                                                    Lit
                                                                                                                      (Word8
                                                                                                                        (n2w
                                                                                                                          3))],
                                                                                                                Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      24))],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  3))]],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 52))],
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
                                                                                                                  224)),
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
                                                                                                                                                "v2")))],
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
                                                                                                                              56))],
                                                                                                                    Lit
                                                                                                                      (Word8
                                                                                                                        (n2w
                                                                                                                          3))],
                                                                                                                Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      5))]],
                                                                                                        App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
                                                                                                            (WordT W8))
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
                                                                                                                                        "v2")))],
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
                                                                                                                      248))],
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  3))]],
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
                                                                                                                                            "v1")))],
                                                                                                                                Lit
                                                                                                                                  (Word64
                                                                                                                                    (n2w
                                                                                                                                      8))],
                                                                                                                            Lit
                                                                                                                              (Word64
                                                                                                                                (n2w
                                                                                                                                  255))],
                                                                                                                        Lit
                                                                                                                          (Word64
                                                                                                                            (n2w
                                                                                                                              0))]]],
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
                                                                                                                                                "v1")))],
                                                                                                                                    Lit
                                                                                                                                      (Word64
                                                                                                                                        (n2w
                                                                                                                                          0))],
                                                                                                                                Lit
                                                                                                                                  (Word64
                                                                                                                                    (n2w
                                                                                                                                      255))],
                                                                                                                            Lit
                                                                                                                              (Word64
                                                                                                                                (n2w
                                                                                                                                  0))]]],
                                                                                                                Lit
                                                                                                                  (Word8
                                                                                                                    (n2w
                                                                                                                      0))],
                                                                                                            Con
                                                                                                              (some
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "[]"))))
                                                                                                              []]]]]]]]]]]]]]]]]]]]]]]]])))))

/- HOL4: mipsProg_env = write «mips_enc_const» mips_enc_const_v empty_env -/
def mipsProg_env : sem_env v := write (implode (lit "mips_enc_const")) mips_enc_const_v empty_env

/- HOL4: mips_enc_Skip = mips_enc (Inst Skip) -/
def mips_enc_Skip : List (word (Fin 8)) := mips_enc (Inst Skip)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def mips_enc_skip_v : v := (HOL.Aux.specPick fun x => LIST_TYPE WORD mips_enc_Skip x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env mipsProg_env (merge_env riscvProg_env_56 init_env))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]) →
          refs' = [])).val

/- HOL4: mipsProg_env_0 = write «mips_enc_skip» mips_enc_skip_v mipsProg_env -/
def mipsProg_env_0 : sem_env v := write (implode (lit "mips_enc_skip")) mips_enc_skip_v mipsProg_env

/- HOL4: mips_enc_loc_v =
  Closure (merge_env mipsProg_env_0 (merge_env riscvProg_env_56 init_env)) «v2»
    (Fun «v1»
       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 31)])
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFF8008w)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v1»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
                    Lit (Word64 32775w)]))
             (Con (SOME (Short «::»))
                [Lit (Word8 4w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 16w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 103w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 255w);
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 8w)];
                                                  Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 0w)];
                                                     Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «[]»)) []]]]]]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 4w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 16w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 60w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 1w);
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 24w)];
                                                  Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 16w)];
                                                     Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 52w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 33w);
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 8w)];
                                                              Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                       Lit (Word64 0xFFFFFFFFFFFFFFF8w)];
                                                                    Lit (Word64 0w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 0w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 63w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 248w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 45w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]))
          (If
             (Log Andalso
                (App Opapp
                   [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFF800Cw)];
                    App (FromTo IntT (WordT W64)) [Var (Short «v1»)]])
                (App Opapp
                   [App Opapp
                      [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
                    Lit (Word64 32779w)]))
             (Con (SOME (Short «::»))
                [Lit (Word8 55w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 225w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 4w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 16w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 103w);
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 224w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 0xFFFFFFFFFFFFFFF4w)]; Lit (Word64 8w)];
                                                              Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                       Lit (Word64 0xFFFFFFFFFFFFFFF4w)];
                                                                    Lit (Word64 0w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 52w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 63w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]])
             (Con (SOME (Short «::»))
                [Lit (Word8 55w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 225w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 4w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 16w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 60w);
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                           Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]; Lit (Word8 3w)];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith Add (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 0xFFFFFFFFFFFFFFF4w)]; Lit (Word64 24w)];
                                                              Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith Add (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                       Lit (Word64 0xFFFFFFFFFFFFFFF4w)];
                                                                    Lit (Word64 16w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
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
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 6w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 52w)];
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
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                             Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                       Lit (Word8 56w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 5w)]];
                                                           App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                       Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                 Lit (Word8 248w)]; Lit (Word8 3w)]];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Add (WordT W64))
                                                                               [App (FromTo IntT (WordT W64))
                                                                                  [Var (Short «v1»)];
                                                                                Lit (Word64 0xFFFFFFFFFFFFFFF4w)];
                                                                             Lit (Word64 8w)]; Lit (Word64 255w)];
                                                                       Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                           Con (SOME (Short «::»))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                   [App (FromTo (WordT W64) IntT)
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (Arith And (WordT W64))
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith Add (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v1»)];
                                                                                   Lit (Word64 0xFFFFFFFFFFFFFFF4w)];
                                                                                Lit (Word64 0w)]; Lit (Word64 255w)];
                                                                          Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                              Con (SOME (Short «::»))
                                                                [App (Arith And (WordT W8))
                                                                   [Lit (Word8 3w);
                                                                    App (Arith (Shift Lsr) (WordT W8))
                                                                      [App (Arith And (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [Var (Short «v2»)]; Lit (Word8 3w)];
                                                                                Lit (Word8 6w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 24w)]; Lit (Word8 3w)]];
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith And (WordT W8))
                                                                         [Lit (Word8 224w);
                                                                          App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v2»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 56w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 5w)]];
                                                                       Lit (Word8 31w)];
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v2»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)];
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 45w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 52w);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Word8 63w);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Word8 0w);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 0w);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])))) -/
def mips_enc_loc_v : v :=
  Closure (merge_env mipsProg_env_0 (merge_env riscvProg_env_56 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If (App (ast.Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 31))])
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709518856))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
                Lit (Word64 (n2w 32775))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 4)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 16)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 103)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 255)),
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
                                                                  Lit (Word64 (n2w 18446744073709551608))],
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
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (Word64 (n2w 18446744073709551608))],
                                                                  Lit (Word64 (n2w 0))],
                                                              Lit (Word64 (n2w 255))],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 4)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 16)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 60)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 1)),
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
                                                                  Lit (Word64 (n2w 18446744073709551608))],
                                                              Lit (Word64 (n2w 24))],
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
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v1")))],
                                                                      Lit (Word64 (n2w 18446744073709551608))],
                                                                  Lit (Word64 (n2w 16))],
                                                              Lit (Word64 (n2w 255))],
                                                          Lit (Word64 (n2w 0))]]],
                                              Lit (Word8 (n2w 0))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 52)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 33)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446744073709551608))],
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
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18446744073709551608))],
                                                                                  Lit (Word64 (n2w 0))],
                                                                              Lit (Word64 (n2w 255))],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 0)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 63)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 248)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 45)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]]]]]]]]]]))
        (If
          (Log Andalso
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    Lit (Word64 (n2w 18446744073709518860))],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
                Lit (Word64 (n2w 32779))]))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 55)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 225)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 4)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 16)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 103)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith ast.Or (WordT W8))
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
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 224))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446744073709551604))],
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
                                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18446744073709551604))],
                                                                                  Lit (Word64 (n2w 0))],
                                                                              Lit (Word64 (n2w 255))],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 52)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 63)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 0)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 0)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]]]]]]]]]]]]]])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 55)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 225)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 4)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 16)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 60)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 248))],
                                                      Lit (Word8 (n2w 3))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446744073709551604))],
                                                                              Lit (Word64 (n2w 24))],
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
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit
                                                                                        (Word64
                                                                                          (n2w 18446744073709551604))],
                                                                                  Lit (Word64 (n2w 16))],
                                                                              Lit (Word64 (n2w 255))],
                                                                          Lit (Word64 (n2w 0))]]],
                                                              Lit (Word8 (n2w 0))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.Or (WordT W8))
                                                                [App (ast.Arith ast.And (WordT W8))
                                                                    [Lit (Word8 (n2w 3)),
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                                                                                    (lit "v2")))],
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
                                                                                                              "v2")))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 56))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 5))]],
                                                                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                                                                                    (lit "v2")))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 3))],
                                                                              Lit (Word8 (n2w 248))],
                                                                          Lit (Word8 (n2w 3))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v1")))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446744073709551604))],
                                                                                              Lit (Word64 (n2w 8))],
                                                                                          Lit (Word64 (n2w 255))],
                                                                                      Lit (Word64 (n2w 0))]]],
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
                                                                                                  (ast.Shift Lsr)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.Add
                                                                                                      (WordT W64))
                                                                                                    [App
                                                                                                        (FromTo IntT
                                                                                                          (WordT W64))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v1")))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            18446744073709551604))],
                                                                                                  Lit (Word64 (n2w 0))],
                                                                                              Lit (Word64 (n2w 255))],
                                                                                          Lit (Word64 (n2w 0))]]],
                                                                              Lit (Word8 (n2w 0))],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [App (ast.Arith ast.And (WordT W8))
                                                                                [Lit (Word8 (n2w 3)),
                                                                                  App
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
                                                                                                                  "v2")))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 6))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 24))],
                                                                                      Lit (Word8 (n2w 3))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
                                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                                        [Lit (Word8 (n2w 224)),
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
                                                                                                                              "v2")))],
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
                                                                                                          (n2w 56))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 5))]],
                                                                                      Lit (Word8 (n2w 31))],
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
                                                                                                                          "v2")))],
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
                                                                                                  Lit
                                                                                                    (Word8 (n2w 248))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (Word8 (n2w 45)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 52)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 63)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8 (n2w 0)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w 0)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: mipsProg_env_1 = write «mips_enc_loc» mips_enc_loc_v mipsProg_env_0 -/
def mipsProg_env_1 : sem_env v := write (implode (lit "mips_enc_loc")) mips_enc_loc_v mipsProg_env_0

/- HOL4: mips_enc_call_v =
  Closure (merge_env mipsProg_env_1 (merge_env riscvProg_env_56 init_env)) «v1»
    (If
       (Log Andalso
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFE0004w)];
              App (FromTo IntT (WordT W64)) [Var (Short «v1»)]])
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
              Lit (Word64 0x20003w)]))
       (Con (SOME (Short «::»))
          [Lit (Word8 4w);
           Con (SOME (Short «::»))
             [Lit (Word8 17w);
              Con (SOME (Short «::»))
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
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 2w)];
                                               Lit (Word64 65535w)]; Lit (Word64 48w)];
                                         Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 56w)]; Lit (Word64 48w)];
                                Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                 Con (SOME (Short «::»))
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
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 2w)];
                                                  Lit (Word64 65535w)]; Lit (Word64 48w)];
                                            Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 48w)]; Lit (Word64 48w)];
                                   Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]])
       (Con (SOME (Short «::»))
          [Lit (Word8 4w);
           Con (SOME (Short «::»))
             [Lit (Word8 16w);
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 60w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 1w);
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                  Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 24w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                     Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 16w)];
                                               Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 52w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 33w);
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 8w)];
                                                        Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                 Lit (Word64 0xFFFFFFFFFFFFFFF8w)]; Lit (Word64 0w)];
                                                           Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 3w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 225w);
                                                  Con (SOME (Short «::»))
                                                    [Lit (Word8 8w);
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 45w);
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 0w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 32w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 248w);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Word8 9w);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 0w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 0w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 0w);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Word8 0w);
                                                                                Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])) -/
def mips_enc_call_v : v :=
  Closure (merge_env mipsProg_env_1 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (If
      (Log Andalso
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                Lit (Word64 (n2w 18446744073709420548))],
            App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
            Lit (Word64 (n2w 131075))]))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 4)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 17)),
              Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1")))],
                                                              Lit (Word64 (n2w 2))],
                                                          Lit (Word64 (n2w 65535))],
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 18446462598732840960))],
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
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                                  Lit (Word64 (n2w 2))],
                                                              Lit (Word64 (n2w 65535))],
                                                          Lit (Word64 (n2w 48))],
                                                      Lit (Word64 (n2w 18446462598732840960))],
                                                  Lit (Word64 (n2w 48))],
                                              Lit (Word64 (n2w 48))],
                                          Lit (Word64 (n2w 71776119061217280))],
                                      Lit (Word64 (n2w 48))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 4)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 16)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 60)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 1)),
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
                                                              Lit (Word64 (n2w 18446744073709551608))],
                                                          Lit (Word64 (n2w 24))],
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
                                                                  Lit (Word64 (n2w 18446744073709551608))],
                                                              Lit (Word64 (n2w 16))],
                                                          Lit (Word64 (n2w 255))],
                                                      Lit (Word64 (n2w 0))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 52)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 33)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.Add (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 18446744073709551608))],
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
                                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446744073709551608))],
                                                                              Lit (Word64 (n2w 0))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 3)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 225)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Lit (Word8 (n2w 8)),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Lit (Word8 (n2w 45)),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 0)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 32)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 248)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 9)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (Word8 (n2w 0)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 0)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 0)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8 (n2w 0)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "[]"))))
                                                                                                        []]]]]]]]]]]]]]]]]]]]]]]]]))

/- HOL4: mipsProg_env_2 = write «mips_enc_call» mips_enc_call_v mipsProg_env_1 -/
def mipsProg_env_2 : sem_env v := write (implode (lit "mips_enc_call")) mips_enc_call_v mipsProg_env_1

/- HOL4: mips_enc_jumpcmp_nottest_imm_v =
  Closure (merge_env mipsProg_env_2 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                          Lit (Word8 5w)]]; Lit (Word8 1w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 20w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_nottest_imm_v : v :=
  Closure (merge_env mipsProg_env_2 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 56))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 5))]],
                    Lit (Word8 (n2w 1))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 20)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_3 = write «mips_enc_jumpcmp_nottest_imm» mips_enc_jumpcmp_nottest_imm_v mipsProg_env_2 -/
def mipsProg_env_3 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_nottest_imm")) mips_enc_jumpcmp_nottest_imm_v mipsProg_env_2

/- HOL4: mips_enc_jumpcmp_notless_imm_v =
  Closure (merge_env mipsProg_env_3 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 40w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                          Lit (Word8 5w)]]; Lit (Word8 1w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_notless_imm_v : v :=
  Closure (merge_env mipsProg_env_3 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 24))],
                        Lit (Word8 (n2w 3))]],
                Lit (Word8 (n2w 40))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 56))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 5))]],
                    Lit (Word8 (n2w 1))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_4 = write «mips_enc_jumpcmp_notless_imm» mips_enc_jumpcmp_notless_imm_v mipsProg_env_3 -/
def mipsProg_env_4 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_notless_imm")) mips_enc_jumpcmp_notless_imm_v mipsProg_env_3

/- HOL4: mips_enc_jumpcmp_notlower_imm_v =
  Closure (merge_env mipsProg_env_4 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 44w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                          Lit (Word8 5w)]]; Lit (Word8 1w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_notlower_imm_v : v :=
  Closure (merge_env mipsProg_env_4 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 24))],
                        Lit (Word8 (n2w 3))]],
                Lit (Word8 (n2w 44))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 56))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 5))]],
                    Lit (Word8 (n2w 1))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_5 = write «mips_enc_jumpcmp_notlower_imm» mips_enc_jumpcmp_notlower_imm_v mipsProg_env_4 -/
def mipsProg_env_5 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_notlower_imm")) mips_enc_jumpcmp_notlower_imm_v mipsProg_env_4

/- HOL4: mips_enc_jumpcmp_notequal_imm_v =
  Closure (merge_env mipsProg_env_5 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [Lit (Word8 100w);
              Con (SOME (Short «::»))
                [Lit (Word8 1w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 3w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                            Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                             Lit (Word8 20w)];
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                                      Lit (Word8 5w)]]; Lit (Word8 1w)];
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_notequal_imm_v : v :=
  Closure (merge_env mipsProg_env_5 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 100)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 1)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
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
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 6))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 24))],
                                        Lit (Word8 (n2w 3))]],
                                Lit (Word8 (n2w 20))],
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
                                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 56))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 5))]],
                                    Lit (Word8 (n2w 1))],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_6 = write «mips_enc_jumpcmp_notequal_imm» mips_enc_jumpcmp_notequal_imm_v mipsProg_env_5 -/
def mipsProg_env_6 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_notequal_imm")) mips_enc_jumpcmp_notequal_imm_v mipsProg_env_5

/- HOL4: mips_enc_jumpcmp_test_imm_v =
  Closure (merge_env mipsProg_env_6 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                          Lit (Word8 5w)]]; Lit (Word8 1w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_test_imm_v : v :=
  Closure (merge_env mipsProg_env_6 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 56))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 5))]],
                    Lit (Word8 (n2w 1))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_7 = write «mips_enc_jumpcmp_test_imm» mips_enc_jumpcmp_test_imm_v mipsProg_env_6 -/
def mipsProg_env_7 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_test_imm")) mips_enc_jumpcmp_test_imm_v mipsProg_env_6

/- HOL4: mips_enc_jumpcmp_less_imm_v =
  Closure (merge_env mipsProg_env_7 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 40w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                          Lit (Word8 5w)]]; Lit (Word8 1w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 20w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_less_imm_v : v :=
  Closure (merge_env mipsProg_env_7 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 24))],
                        Lit (Word8 (n2w 3))]],
                Lit (Word8 (n2w 40))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 56))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 5))]],
                    Lit (Word8 (n2w 1))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 20)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_8 = write «mips_enc_jumpcmp_less_imm» mips_enc_jumpcmp_less_imm_v mipsProg_env_7 -/
def mipsProg_env_8 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_less_imm")) mips_enc_jumpcmp_less_imm_v mipsProg_env_7

/- HOL4: mips_enc_jumpcmp_lower_imm_v =
  Closure (merge_env mipsProg_env_8 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 44w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                          Lit (Word8 5w)]]; Lit (Word8 1w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 20w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_lower_imm_v : v :=
  Closure (merge_env mipsProg_env_8 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 24))],
                        Lit (Word8 (n2w 3))]],
                Lit (Word8 (n2w 44))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 56))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 5))]],
                    Lit (Word8 (n2w 1))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 20)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_9 = write «mips_enc_jumpcmp_lower_imm» mips_enc_jumpcmp_lower_imm_v mipsProg_env_8 -/
def mipsProg_env_9 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_lower_imm")) mips_enc_jumpcmp_lower_imm_v mipsProg_env_8

/- HOL4: mips_enc_jumpcmp_equal_imm_v =
  Closure (merge_env mipsProg_env_9 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [Lit (Word8 100w);
              Con (SOME (Short «::»))
                [Lit (Word8 1w);
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 8w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 3w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                            Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
                             Lit (Word8 16w)];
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)];
                                      Lit (Word8 5w)]]; Lit (Word8 1w)];
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_equal_imm_v : v :=
  Closure (merge_env mipsProg_env_9 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 100)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 1)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1")))],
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
                                                  [Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 0))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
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
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 6))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 24))],
                                        Lit (Word8 (n2w 3))]],
                                Lit (Word8 (n2w 16))],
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
                                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 56))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 5))]],
                                    Lit (Word8 (n2w 1))],
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_10 = write «mips_enc_jumpcmp_equal_imm» mips_enc_jumpcmp_equal_imm_v mipsProg_env_9 -/
def mipsProg_env_10 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_equal_imm")) mips_enc_jumpcmp_equal_imm_v mipsProg_env_9

/- HOL4: mips_enc_jumpcmp_nottest_reg_v =
  Closure (merge_env mipsProg_env_10 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 3w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                   [Lit (Word8 8w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 36w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 20w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_nottest_reg_v : v :=
  Closure (merge_env mipsProg_env_10 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 3)),
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))]],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                  [Lit (Word8 (n2w 8)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 36)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 20)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_11 = write «mips_enc_jumpcmp_nottest_reg» mips_enc_jumpcmp_nottest_reg_v mipsProg_env_10 -/
def mipsProg_env_11 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_nottest_reg")) mips_enc_jumpcmp_nottest_reg_v mipsProg_env_10

/- HOL4: mips_enc_jumpcmp_notless_reg_v =
  Closure (merge_env mipsProg_env_11 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 3w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                   [Lit (Word8 8w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 42w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_notless_reg_v : v :=
  Closure (merge_env mipsProg_env_11 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 3)),
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))]],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                  [Lit (Word8 (n2w 8)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 42)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_12 = write «mips_enc_jumpcmp_notless_reg» mips_enc_jumpcmp_notless_reg_v mipsProg_env_11 -/
def mipsProg_env_12 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_notless_reg")) mips_enc_jumpcmp_notless_reg_v mipsProg_env_11

/- HOL4: mips_enc_jumpcmp_notlower_reg_v =
  Closure (merge_env mipsProg_env_12 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 3w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                   [Lit (Word8 8w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 43w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_notlower_reg_v : v :=
  Closure (merge_env mipsProg_env_12 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 3)),
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))]],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                  [Lit (Word8 (n2w 8)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 43)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_13 = write «mips_enc_jumpcmp_notlower_reg» mips_enc_jumpcmp_notlower_reg_v mipsProg_env_12 -/
def mipsProg_env_13 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_notlower_reg")) mips_enc_jumpcmp_notlower_reg_v mipsProg_env_12

/- HOL4: mips_enc_jumpcmp_notequal_reg_v =
  Closure (merge_env mipsProg_env_13 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 20w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                                        [App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 2w)];
                                                  Lit (Word64 65535w)]; Lit (Word64 48w)];
                                            Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 56w)]; Lit (Word64 48w)];
                                   Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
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
                                                        Lit (Word64 2w)]; Lit (Word64 65535w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 48w)]; Lit (Word64 48w)];
                                      Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]))) -/
def mips_enc_jumpcmp_notequal_reg_v : v :=
  Closure (merge_env mipsProg_env_13 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 24))],
                        Lit (Word8 (n2w 3))]],
                Lit (Word8 (n2w 20))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (Word64 (n2w 2))],
                                                            Lit (Word64 (n2w 65535))],
                                                        Lit (Word64 (n2w 48))],
                                                    Lit (Word64 (n2w 18446462598732840960))],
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
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (FromTo IntT (WordT W64))
                                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                                    Lit (Word64 (n2w 2))],
                                                                Lit (Word64 (n2w 65535))],
                                                            Lit (Word64 (n2w 48))],
                                                        Lit (Word64 (n2w 18446462598732840960))],
                                                    Lit (Word64 (n2w 48))],
                                                Lit (Word64 (n2w 48))],
                                            Lit (Word64 (n2w 71776119061217280))],
                                        Lit (Word64 (n2w 48))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])))

/- HOL4: mipsProg_env_14 = write «mips_enc_jumpcmp_notequal_reg» mips_enc_jumpcmp_notequal_reg_v mipsProg_env_13 -/
def mipsProg_env_14 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_notequal_reg")) mips_enc_jumpcmp_notequal_reg_v mipsProg_env_13

/- HOL4: mips_enc_jumpcmp_test_reg_v =
  Closure (merge_env mipsProg_env_14 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 3w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                   [Lit (Word8 8w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 36w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_test_reg_v : v :=
  Closure (merge_env mipsProg_env_14 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 3)),
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))]],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                  [Lit (Word8 (n2w 8)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 36)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 16)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_15 = write «mips_enc_jumpcmp_test_reg» mips_enc_jumpcmp_test_reg_v mipsProg_env_14 -/
def mipsProg_env_15 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_test_reg")) mips_enc_jumpcmp_test_reg_v mipsProg_env_14

/- HOL4: mips_enc_jumpcmp_less_reg_v =
  Closure (merge_env mipsProg_env_15 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 3w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                   [Lit (Word8 8w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 42w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 20w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_less_reg_v : v :=
  Closure (merge_env mipsProg_env_15 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 3)),
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))]],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                  [Lit (Word8 (n2w 8)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 42)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 20)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_16 = write «mips_enc_jumpcmp_less_reg» mips_enc_jumpcmp_less_reg_v mipsProg_env_15 -/
def mipsProg_env_16 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_less_reg")) mips_enc_jumpcmp_less_reg_v mipsProg_env_15

/- HOL4: mips_enc_jumpcmp_lower_reg_v =
  Closure (merge_env mipsProg_env_16 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith And (WordT W8))
                [Lit (Word8 3w);
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                   [Lit (Word8 8w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 43w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 20w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 32w);
                             Con (SOME (Short «::»))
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
                                                                 Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                           Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                     Lit (Word64 56w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «::»))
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
                                                                    Lit (Word64 2w)]; Lit (Word64 65535w)];
                                                              Lit (Word64 48w)]; Lit (Word64 0xFFFE000000000000w)];
                                                        Lit (Word64 48w)]; Lit (Word64 48w)];
                                                  Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 0w);
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 0w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 0w);
                                            Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]]]]]))) -/
def mips_enc_jumpcmp_lower_reg_v : v :=
  Closure (merge_env mipsProg_env_16 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 3)),
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word8 (n2w 3))],
                                Lit (Word8 (n2w 6))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 24))],
                    Lit (Word8 (n2w 3))]],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                  [Lit (Word8 (n2w 8)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 43)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 20)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 32)),
                                Con (some («namespace».Short (implode (lit "::"))))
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
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v2")))],
                                                                                Lit (Word64 (n2w 2))],
                                                                            Lit (Word64 (n2w 65535))],
                                                                        Lit (Word64 (n2w 48))],
                                                                    Lit (Word64 (n2w 18446181123756130304))],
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
                                                                                    Lit (Word64 (n2w 2))],
                                                                                Lit (Word64 (n2w 65535))],
                                                                            Lit (Word64 (n2w 48))],
                                                                        Lit (Word64 (n2w 18446181123756130304))],
                                                                    Lit (Word64 (n2w 48))],
                                                                Lit (Word64 (n2w 48))],
                                                            Lit (Word64 (n2w 71776119061217280))],
                                                        Lit (Word64 (n2w 48))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (Word8 (n2w 0)),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 0)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]]]]]]]]]])))

/- HOL4: mipsProg_env_17 = write «mips_enc_jumpcmp_lower_reg» mips_enc_jumpcmp_lower_reg_v mipsProg_env_16 -/
def mipsProg_env_17 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_lower_reg")) mips_enc_jumpcmp_lower_reg_v mipsProg_env_16

/- HOL4: mips_enc_jumpcmp_equal_reg_v =
  Closure (merge_env mipsProg_env_17 (merge_env riscvProg_env_56 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]]; Lit (Word8 16w)];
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
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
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
                                        [App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 2w)];
                                                  Lit (Word64 65535w)]; Lit (Word64 48w)];
                                            Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 56w)]; Lit (Word64 48w)];
                                   Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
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
                                                        Lit (Word64 2w)]; Lit (Word64 65535w)]; Lit (Word64 48w)];
                                               Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 48w)]; Lit (Word64 48w)];
                                      Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]))) -/
def mips_enc_jumpcmp_equal_reg_v : v :=
  Closure (merge_env mipsProg_env_17 (merge_env riscvProg_env_56 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 3)),
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 6))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 24))],
                        Lit (Word8 (n2w 3))]],
                Lit (Word8 (n2w 16))],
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
                                                  [Ident («namespace».Short (implode (lit "v3")))],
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
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                                Lit (Word64 (n2w 2))],
                                                            Lit (Word64 (n2w 65535))],
                                                        Lit (Word64 (n2w 48))],
                                                    Lit (Word64 (n2w 18446462598732840960))],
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
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (FromTo IntT (WordT W64))
                                                                      [Ident («namespace».Short (implode (lit "v2")))],
                                                                    Lit (Word64 (n2w 2))],
                                                                Lit (Word64 (n2w 65535))],
                                                            Lit (Word64 (n2w 48))],
                                                        Lit (Word64 (n2w 18446462598732840960))],
                                                    Lit (Word64 (n2w 48))],
                                                Lit (Word64 (n2w 48))],
                                            Lit (Word64 (n2w 71776119061217280))],
                                        Lit (Word64 (n2w 48))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])))

/- HOL4: mipsProg_env_18 = write «mips_enc_jumpcmp_equal_reg» mips_enc_jumpcmp_equal_reg_v mipsProg_env_17 -/
def mipsProg_env_18 : sem_env v :=
  write (implode (lit "mips_enc_jumpcmp_equal_reg")) mips_enc_jumpcmp_equal_reg_v mipsProg_env_17

/- HOL4: mips_enc_jump_v =
  Closure (merge_env mipsProg_env_18 (merge_env riscvProg_env_56 init_env)) «v1»
    (If
       (Log Andalso
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFFE0004w)];
              App (FromTo IntT (WordT W64)) [Var (Short «v1»)]])
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
              Lit (Word64 0x20003w)]))
       (Con (SOME (Short «::»))
          [Lit (Word8 16w);
           Con (SOME (Short «::»))
             [Lit (Word8 0w);
              Con (SOME (Short «::»))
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
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 2w)];
                                               Lit (Word64 65535w)]; Lit (Word64 48w)];
                                         Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 56w)]; Lit (Word64 48w)];
                                Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                 Con (SOME (Short «::»))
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
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 2w)];
                                                  Lit (Word64 65535w)]; Lit (Word64 48w)];
                                            Lit (Word64 0xFFFF000000000000w)]; Lit (Word64 48w)]; Lit (Word64 48w)];
                                   Lit (Word64 0xFF000000000000w)]; Lit (Word64 48w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]])
       (Con (SOME (Short «::»))
          [Lit (Word8 55w);
           Con (SOME (Short «::»))
             [Lit (Word8 254w);
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 4w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 16w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 60w);
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 1w);
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Add (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                              Lit (Word64 0xFFFFFFFFFFFFFFF4w)]; Lit (Word64 24w)];
                                                        Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Add (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                 Lit (Word64 0xFFFFFFFFFFFFFFF4w)]; Lit (Word64 16w)];
                                                           Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 52w);
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 33w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith Add (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)];
                                                                          Lit (Word64 0xFFFFFFFFFFFFFFF4w)];
                                                                       Lit (Word64 8w)]; Lit (Word64 255w)];
                                                                 Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (Arith Add (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v1»)];
                                                                             Lit (Word64 0xFFFFFFFFFFFFFFF4w)];
                                                                          Lit (Word64 0w)]; Lit (Word64 255w)];
                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 3w);
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 225w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 8w);
                                                                 Con (SOME (Short «::»))
                                                                   [Lit (Word8 45w);
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 0w);
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 32w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 0w);
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Word8 8w);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Word8 55w);
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 223w);
                                                                                      Con (SOME (Short «::»))
                                                                                        [Lit (Word8 0w);
                                                                                         Con (SOME (Short «::»))
                                                                                           [Lit (Word8 0w);
                                                                                            Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]]]]]])) -/
def mips_enc_jump_v : v :=
  Closure (merge_env mipsProg_env_18 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (If
      (Log Andalso
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                Lit (Word64 (n2w 18446744073709420548))],
            App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "arm8Prog")) («namespace».Short (implode (lit "word_le_1")))),
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
            Lit (Word64 (n2w 131075))]))
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 16)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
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
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1")))],
                                                              Lit (Word64 (n2w 2))],
                                                          Lit (Word64 (n2w 65535))],
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 18446462598732840960))],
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
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                                  Lit (Word64 (n2w 2))],
                                                              Lit (Word64 (n2w 65535))],
                                                          Lit (Word64 (n2w 48))],
                                                      Lit (Word64 (n2w 18446462598732840960))],
                                                  Lit (Word64 (n2w 48))],
                                              Lit (Word64 (n2w 48))],
                                          Lit (Word64 (n2w 71776119061217280))],
                                      Lit (Word64 (n2w 48))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 55)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 254)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 4)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 16)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 60)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 1)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.And (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith ast.Add (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 18446744073709551604))],
                                                                          Lit (Word64 (n2w 24))],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit
                                                                                    (Word64
                                                                                      (n2w 18446744073709551604))],
                                                                              Lit (Word64 (n2w 16))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 52)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Lit (Word8 (n2w 33)),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.And (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.Add
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v1")))],
                                                                                              Lit
                                                                                                (Word64
                                                                                                  (n2w
                                                                                                    18446744073709551604))],
                                                                                          Lit (Word64 (n2w 8))],
                                                                                      Lit (Word64 (n2w 255))],
                                                                                  Lit (Word64 (n2w 0))]]],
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
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W64))
                                                                                            [App
                                                                                                (ast.Arith ast.Add
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v1")))],
                                                                                                  Lit
                                                                                                    (Word64
                                                                                                      (n2w
                                                                                                        18446744073709551604))],
                                                                                              Lit (Word64 (n2w 0))],
                                                                                          Lit (Word64 (n2w 255))],
                                                                                      Lit (Word64 (n2w 0))]]],
                                                                          Lit (Word8 (n2w 0))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 3)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 225)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Lit (Word8 (n2w 8)),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Lit (Word8 (n2w 45)),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (Word8 (n2w 0)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 32)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Lit (Word8 (n2w 0)),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Lit
                                                                                                        (Word8 (n2w 8)),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w 55)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Lit
                                                                                                                (Word8
                                                                                                                  (n2w
                                                                                                                    223)),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "::"))))
                                                                                                                [Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        0)),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Short
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "::"))))
                                                                                                                    [Lit
                                                                                                                        (Word8
                                                                                                                          (n2w
                                                                                                                            0)),
                                                                                                                      Con
                                                                                                                        (some
                                                                                                                          («namespace».Short
                                                                                                                            (implode
                                                                                                                              (lit
                                                                                                                                "[]"))))
                                                                                                                        []]]]]]]]]]]]]]]]]]]]]]]]]]]]]))

/- HOL4: mipsProg_env_19 = write «mips_enc_jump» mips_enc_jump_v mipsProg_env_18 -/
def mipsProg_env_19 : sem_env v := write (implode (lit "mips_enc_jump")) mips_enc_jump_v mipsProg_env_18

/- HOL4: mips_enc_jumpreg_v =
  Closure (merge_env mipsProg_env_19 (merge_env riscvProg_env_56 init_env)) «v1»
    (Con (SOME (Short «::»))
       [App (Arith And (WordT W8))
          [Lit (Word8 3w);
           App (Arith (Shift Lsr) (WordT W8))
             [App (Arith And (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                    Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
        Con (SOME (Short «::»))
          [App (Arith And (WordT W8))
             [Lit (Word8 224w);
              App (Arith (Shift Lsl) (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                          Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
           Con (SOME (Short «::»))
             [Lit (Word8 0w);
              Con (SOME (Short «::»))
                [Lit (Word8 8w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]]]]]) -/
def mips_enc_jumpreg_v : v :=
  Closure (merge_env mipsProg_env_19 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [App (ast.Arith ast.And (WordT W8))
          [Lit (Word8 (n2w 3)),
            App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 6))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 24))],
                Lit (Word8 (n2w 3))]],
        Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.And (WordT W8))
              [Lit (Word8 (n2w 224)),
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
                            Lit (Word8 (n2w 56))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 5))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 8)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])

/- HOL4: mipsProg_env_20 = write «mips_enc_jumpreg» mips_enc_jumpreg_v mipsProg_env_19 -/
def mipsProg_env_20 : sem_env v := write (implode (lit "mips_enc_jumpreg")) mips_enc_jumpreg_v mipsProg_env_19

/- HOL4: mips_enc_mem_store_v =
  Closure (merge_env mipsProg_env_20 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 252w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_store_v : v :=
  Closure (merge_env mipsProg_env_20 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 252))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_21 = write «mips_enc_mem_store» mips_enc_mem_store_v mipsProg_env_20 -/
def mipsProg_env_21 : sem_env v :=
  write (implode (lit "mips_enc_mem_store")) mips_enc_mem_store_v mipsProg_env_20

/- HOL4: mips_enc_mem_store8_v =
  Closure (merge_env mipsProg_env_21 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 160w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_store8_v : v :=
  Closure (merge_env mipsProg_env_21 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 160))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_22 = write «mips_enc_mem_store8» mips_enc_mem_store8_v mipsProg_env_21 -/
def mipsProg_env_22 : sem_env v :=
  write (implode (lit "mips_enc_mem_store8")) mips_enc_mem_store8_v mipsProg_env_21

/- HOL4: mips_enc_mem_store16_v =
  Closure (merge_env mipsProg_env_22 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 164w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_store16_v : v :=
  Closure (merge_env mipsProg_env_22 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 164))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_23 = write «mips_enc_mem_store16» mips_enc_mem_store16_v mipsProg_env_22 -/
def mipsProg_env_23 : sem_env v :=
  write (implode (lit "mips_enc_mem_store16")) mips_enc_mem_store16_v mipsProg_env_22

/- HOL4: mips_enc_mem_store32_v =
  Closure (merge_env mipsProg_env_23 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 172w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_store32_v : v :=
  Closure (merge_env mipsProg_env_23 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 172))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_24 = write «mips_enc_mem_store32» mips_enc_mem_store32_v mipsProg_env_23 -/
def mipsProg_env_24 : sem_env v :=
  write (implode (lit "mips_enc_mem_store32")) mips_enc_mem_store32_v mipsProg_env_23

/- HOL4: mips_enc_mem_load_v =
  Closure (merge_env mipsProg_env_24 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 220w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_load_v : v :=
  Closure (merge_env mipsProg_env_24 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 220))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_25 = write «mips_enc_mem_load» mips_enc_mem_load_v mipsProg_env_24 -/
def mipsProg_env_25 : sem_env v :=
  write (implode (lit "mips_enc_mem_load")) mips_enc_mem_load_v mipsProg_env_24

/- HOL4: mips_enc_mem_load8_v =
  Closure (merge_env mipsProg_env_25 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 144w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_load8_v : v :=
  Closure (merge_env mipsProg_env_25 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 144))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_26 = write «mips_enc_mem_load8» mips_enc_mem_load8_v mipsProg_env_25 -/
def mipsProg_env_26 : sem_env v :=
  write (implode (lit "mips_enc_mem_load8")) mips_enc_mem_load8_v mipsProg_env_25

/- HOL4: mips_enc_mem_load16_v =
  Closure (merge_env mipsProg_env_26 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 148w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_load16_v : v :=
  Closure (merge_env mipsProg_env_26 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 148))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_27 = write «mips_enc_mem_load16» mips_enc_mem_load16_v mipsProg_env_26 -/
def mipsProg_env_27 : sem_env v :=
  write (implode (lit "mips_enc_mem_load16")) mips_enc_mem_load16_v mipsProg_env_26

/- HOL4: mips_enc_mem_load32_v =
  Closure (merge_env mipsProg_env_27 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                          Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]; Lit (Word8 156w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)];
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
def mips_enc_mem_load32_v : v :=
  Closure (merge_env mipsProg_env_27 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Short (implode (lit "::"))))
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
                Lit (Word8 (n2w 156))],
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
                                Lit (Word8 (n2w 56))],
                            Lit (Word8 (n2w 3))],
                        Lit (Word8 (n2w 5))],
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

/- HOL4: mipsProg_env_28 = write «mips_enc_mem_load32» mips_enc_mem_load32_v mipsProg_env_27 -/
def mipsProg_env_28 : sem_env v :=
  write (implode (lit "mips_enc_mem_load32")) mips_enc_mem_load32_v mipsProg_env_27

/- HOL4: mips_enc_arith_suboverflow_v =
  Closure (merge_env mipsProg_env_28 (merge_env riscvProg_env_56 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Con (SOME (Short «::»))
                [App (Arith And (WordT W8))
                   [Lit (Word8 3w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 6w)];
                             Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [Lit (Word8 8w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 38w);
                          Con (SOME (Short «::»))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 3w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                            Lit (Word8 6w)]; Lit (Word8 3w)]; Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 3w)];
                                               Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                      Lit (Word8 3w)];
                                   Con (SOME (Short «::»))
                                     [Lit (Word8 47w);
                                      Con (SOME (Short «::»))
                                        [App (Arith And (WordT W8))
                                           [Lit (Word8 3w);
                                            App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith And (WordT W8))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (Arith (Shift Lsr) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                           Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                  Lit (Word8 24w)]; Lit (Word8 3w)]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v3»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v1»)];
                                                              Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                     Lit (Word8 248w)]; Lit (Word8 3w)]];
                                            Con (SOME (Short «::»))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                        Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                               Con (SOME (Short «::»))
                                                 [Lit (Word8 38w);
                                                  Con (SOME (Short «::»))
                                                    [App (Arith And (WordT W8))
                                                       [Lit (Word8 3w);
                                                        App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8)) [Var (Short «v4»)];
                                                                       Lit (Word8 3w)]; Lit (Word8 6w)]; Lit (Word8 3w)];
                                                              Lit (Word8 24w)]; Lit (Word8 3w)]];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith And (WordT W8))
                                                          [Lit (Word8 224w);
                                                           App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 56w)]; Lit (Word8 3w)]; Lit (Word8 5w)]];
                                                        Con (SOME (Short «::»))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (Arith (Shift Lsr) (WordT W8))
                                                                [App (Arith And (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith (Shift Lsl) (WordT W8))
                                                                            [App (FromTo IntT (WordT W8))
                                                                               [Var (Short «v4»)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                    Lit (Word8 248w)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                                           Con (SOME (Short «::»))
                                                             [Lit (Word8 39w);
                                                              Con (SOME (Short «::»))
                                                                [Lit (Word8 0w);
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [App (Arith And (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v4»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 3w)]; Lit (Word8 248w)];
                                                                          Lit (Word8 3w)]; Lit (Word8 32w)];
                                                                    Con (SOME (Short «::»))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (Arith (Shift Lsr) (WordT W8))
                                                                            [App (Arith And (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (Arith (Shift Lsr) (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v4»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                          Lit (Word8 3w)];
                                                                       Con (SOME (Short «::»))
                                                                         [Lit (Word8 36w);
                                                                          Con (SOME (Short «::»))
                                                                            [Lit (Word8 0w);
                                                                             Con (SOME (Short «::»))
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
                                                                                      Lit (Word8 248w)]; Lit (Word8 3w)];
                                                                                Con (SOME (Short «::»))
                                                                                  [App (Arith Or (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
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
                                                                                               Lit (Word8 248w)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 7w)];
                                                                                   Con (SOME (Short «::»))
                                                                                     [Lit (Word8 254w);
                                                                                      Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]])))) -/
def mips_enc_arith_suboverflow_v : v :=
  Closure (merge_env mipsProg_env_28 (merge_env riscvProg_env_56 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Short (implode (lit "::"))))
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
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 248))],
                          Lit (Word8 (n2w 3))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 8)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 38)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.And (WordT W8))
                                [Lit (Word8 (n2w 3)),
                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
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
                                      Lit (Word8 (n2w 3))]],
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
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v3")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 248))],
                                          Lit (Word8 (n2w 3))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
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
                                                  Lit (Word8 (n2w 248))],
                                              Lit (Word8 (n2w 3))],
                                          Lit (Word8 (n2w 3))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 47)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App (ast.Arith ast.And (WordT W8))
                                                [Lit (Word8 (n2w 3)),
                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                    [App (ast.Arith ast.And (WordT W8))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 6))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 24))],
                                                      Lit (Word8 (n2w 3))]],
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
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3")))],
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
                                                                        [App (FromTo IntT (WordT W8))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Lit (Word8 (n2w 3))],
                                                                  Lit (Word8 (n2w 3))],
                                                              Lit (Word8 (n2w 248))],
                                                          Lit (Word8 (n2w 3))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                  Lit (Word8 (n2w 248))],
                                                              Lit (Word8 (n2w 3))],
                                                          Lit (Word8 (n2w 3))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Lit (Word8 (n2w 38)),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App (ast.Arith ast.And (WordT W8))
                                                                [Lit (Word8 (n2w 3)),
                                                                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W8))
                                                                                    [App (FromTo IntT (WordT W8))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v4")))],
                                                                                      Lit (Word8 (n2w 3))],
                                                                                  Lit (Word8 (n2w 6))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 24))],
                                                                      Lit (Word8 (n2w 3))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [App (ast.Arith ast.And (WordT W8))
                                                                    [Lit (Word8 (n2w 224)),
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
                                                                                  Lit (Word8 (n2w 56))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 5))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                  Lit (Word8 (n2w 248))],
                                                                              Lit (Word8 (n2w 3))],
                                                                          Lit (Word8 (n2w 3))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (Word8 (n2w 39)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
                                                                            [Lit (Word8 (n2w 0)),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [App (ast.Arith ast.Or (WordT W8))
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
                                                                                                      (ast.Shift Lsr)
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
                                                                                                                      "v4")))],
                                                                                                          Lit
                                                                                                            (Word8
                                                                                                              (n2w 3))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
                                                                                                  Lit (Word8 (n2w 3))],
                                                                                              Lit (Word8 (n2w 248))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Lit (Word8 (n2w 32))],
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
                                                                                                  Lit
                                                                                                    (Word8 (n2w 248))],
                                                                                              Lit (Word8 (n2w 3))],
                                                                                          Lit (Word8 (n2w 3))],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Lit (Word8 (n2w 36)),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Lit (Word8 (n2w 0)),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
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
                                                                                                                248))],
                                                                                                      Lit
                                                                                                        (Word8
                                                                                                          (n2w 3))],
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
                                                                                                                            248))],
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
                                                                                                              (n2w 7))],
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Lit
                                                                                                            (Word8
                                                                                                              (n2w
                                                                                                                254)),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "[]"))))
                                                                                                            []]]]]]]]]]]]]]]]]]]]]]]]]))))

/- HOL4: mipsProg_env_29 = write «mips_enc_arith_suboverflow» mips_enc_arith_suboverflow_v mipsProg_env_28 -/
def mipsProg_env_29 : sem_env v :=
  write (implode (lit "mips_enc_arith_suboverflow")) mips_enc_arith_suboverflow_v mipsProg_env_28

end mipsProg
