import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Arm8Prog
import CakeML.Compiler.Bootstrap.Translation.RiscvProg
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Encoders.Riscv.RiscvTarget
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
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm8Prog3
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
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

/- HOL4: word_lt_v =
  Closure (merge_env empty_env (merge_env arm8Prog_env_71 init_env)) «v1»
    (Fun «v2»
       (App (Test (Compare Lt) IntT)
          [Let (SOME «x») (App (FromTo (WordT W64) IntT) [Var (Short «v1»)])
             (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 9223372036854775808)]) (Var (Short «x»))
                (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 18446744073709551616)]));
           Let (SOME «x») (App (FromTo (WordT W64) IntT) [Var (Short «v2»)])
             (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 9223372036854775808)]) (Var (Short «x»))
                (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 18446744073709551616)]))])) -/
def word_lt_v : v :=
  Closure (merge_env empty_env (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App (ast.Test (Compare Lt) IntT)
        [Let (some (implode (lit "x"))) (App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v1")))])
            (If
              (App (ast.Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 9223372036854775808))])
              (Ident («namespace».Short (implode (lit "x"))))
              (App (ast.Arith ast.Sub IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 18446744073709551616))])),
          Let (some (implode (lit "x")))
            (App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v2")))])
            (If
              (App (ast.Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 9223372036854775808))])
              (Ident («namespace».Short (implode (lit "x"))))
              (App (ast.Arith ast.Sub IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 18446744073709551616))]))]))

/- HOL4: riscvProg_env = write «word_lt» word_lt_v empty_env -/
def riscvProg_env : sem_env v := write (implode (lit "word_lt")) word_lt_v empty_env

/- HOL4: riscv_enc_const_v =
  Closure (merge_env riscvProg_env (merge_env arm8Prog_env_71 init_env)) «v2»
    (Fun «v1»
       (If
          (App (Test Equal (WordT W64))
             [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
              App (Arith Or (WordT W64))
                [App (Arith And (WordT W64)) [Lit (Word64 4095w); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
                 If
                   (App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0x10000000000000w);
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 11w)];
                                Lit (Word64 4095w)]; Lit (Word64 52w)]]; Lit (Word64 0x10000000000000w)])
                   (Lit (Word64 0xFFFFFFFFFFFFF000w)) (Lit (Word64 0w))]])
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
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                                Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 19w)];
              Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith And (WordT W8))
                      [Lit (Word8 15w);
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                                Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 96w)];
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
                         [Lit (Word64 0x80000000w); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]]; Lit (Word64 0w)]))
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
                            [Lit (Word64 0x80000000w); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
                          Lit (Word64 0w)]])))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0x80000000000w);
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]]; Lit (Word64 0w)]])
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 55w)];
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
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Xor (WordT W64))
                                                       [Lit (Word64 0xFFFFF00000000000w);
                                                        App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                 Lit (Word64 12w)]; Lit (Word64 0xFFFFFw)];
                                                           Lit (Word64 44w)]]; Lit (Word64 44w)]; Lit (Word64 44w)];
                                               Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]]; Lit (Word8 0w)];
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
                         [App (Arith Xor (WordT W8))
                            [Lit (Word8 255w);
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]];
                          Con (SOME (Short «::»))
                            [App (Arith Xor (WordT W8))
                               [Lit (Word8 255w);
                                App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 24w)];
                                               Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                           Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                  Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 64w)]];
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
                                                  Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 4w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]]])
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
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                         Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                             Lit (Word8 7w)]]; Lit (Word8 55w)];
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
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 12w)];
                                               Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 16w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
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
                                                       [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                     Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)];
                                            Lit (Word8 3w)]]];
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
                                                  Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 4w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]]]))
             (If
                (App (Arith Not BoolT)
                   [App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0x80000000w); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]]; Lit (Word64 0w)]])
                (App ListAppend
                   [App ListAppend
                      [If
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0x80000000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                         Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]]; Lit (Word64 0w)]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 183w);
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
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Xor (WordT W64))
                                                                [Lit (Word64 0xFFFFF00000000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 12w)];
                                                                       Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)]];
                                                              Lit (Word64 44w)]; Lit (Word64 44w)];
                                                        Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Xor (WordT W8))
                                     [Lit (Word8 255w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 16w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Xor (WordT W8))
                                        [Lit (Word8 255w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 24w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 147w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 207w);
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
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 0w)];
                                                                       Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                                           Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 4w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 183w);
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
                                                           Lit (Word64 12w)]; Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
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
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 24w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 147w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 143w);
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
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 0w)];
                                                                       Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                                           Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 4w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]]);
                       If
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0x80000000000w);
                                   App (Arith Xor (WordT W64))
                                     [Lit (Word64 0xFFFFFFFF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                            Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]]]; Lit (Word64 0w)]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]]; Lit (Word8 55w)];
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
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Xor (WordT W64))
                                                                [Lit (Word64 0xFFFFF00000000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Xor (WordT W64))
                                                                               [Lit (Word64 0xFFFFFFFF00000000w);
                                                                                App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word64 32w)];
                                                                                      Lit (Word64 0xFFFFFFFFw)];
                                                                                   Lit (Word64 32w)]]; Lit (Word64 44w)];
                                                                          Lit (Word64 32w)];
                                                                       Lit (Word64 0xFFFFF00000000w)]; Lit (Word64 12w)]];
                                                              Lit (Word64 44w)]; Lit (Word64 44w)];
                                                        Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                                  [App (Arith Xor (WordT W8))
                                     [Lit (Word8 255w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Xor (WordT W64))
                                                             [Lit (Word64 0xFFFFFFFF00000000w);
                                                              App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                       Lit (Word64 32w)]; Lit (Word64 0xFFFFFFFFw)];
                                                                 Lit (Word64 32w)]]; Lit (Word64 48w)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)];
                                                  Lit (Word64 32w)]]]; Lit (Word8 0w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Xor (WordT W8))
                                        [Lit (Word8 255w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Xor (WordT W64))
                                                                [Lit (Word64 0xFFFFFFFF00000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 32w)];
                                                                       Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]];
                                                              Lit (Word64 56w)]; Lit (Word64 32w)];
                                                        Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                            Lit (Word8 0w)]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 64w)]];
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
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Xor (WordT W64))
                                                                               [Lit (Word64 0xFFFFFFFF00000000w);
                                                                                App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word64 32w)];
                                                                                      Lit (Word64 0xFFFFFFFFw)];
                                                                                   Lit (Word64 32w)]]; Lit (Word64 32w)];
                                                                          Lit (Word64 32w)]; Lit (Word64 0xF00000000w)];
                                                                    Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                        Lit (Word8 4w)]];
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
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith Xor (WordT W64))
                                                                         [Lit (Word64 0xFFFFFFFF00000000w);
                                                                          App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v1»)];
                                                                                   Lit (Word64 32w)];
                                                                                Lit (Word64 0xFFFFFFFFw)];
                                                                             Lit (Word64 32w)]]; Lit (Word64 36w)];
                                                                    Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)];
                                                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]]; Lit (Word8 55w)];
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
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Xor (WordT W64))
                                                                [Lit (Word64 0xFFFFFFFF00000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 32w)];
                                                                       Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]];
                                                              Lit (Word64 44w)]; Lit (Word64 32w)];
                                                        Lit (Word64 0xF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Xor (WordT W64))
                                                          [Lit (Word64 0xFFFFFFFF00000000w);
                                                           App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 32w)]; Lit (Word64 0xFFFFFFFFw)];
                                                              Lit (Word64 32w)]]; Lit (Word64 48w)]; Lit (Word64 32w)];
                                                  Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Xor (WordT W64))
                                                             [Lit (Word64 0xFFFFFFFF00000000w);
                                                              App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                       Lit (Word64 32w)]; Lit (Word64 0xFFFFFFFFw)];
                                                                 Lit (Word64 32w)]]; Lit (Word64 56w)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)];
                                                  Lit (Word64 32w)]]]; Lit (Word8 0w)];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                        Lit (Word8 120w)]; Lit (Word8 3w)]]];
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
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith Xor (WordT W64))
                                                                               [Lit (Word64 0xFFFFFFFF00000000w);
                                                                                App (Arith (Shift Lsl) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v1»)];
                                                                                         Lit (Word64 32w)];
                                                                                      Lit (Word64 0xFFFFFFFFw)];
                                                                                   Lit (Word64 32w)]]; Lit (Word64 32w)];
                                                                          Lit (Word64 32w)]; Lit (Word64 0xF00000000w)];
                                                                    Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                        Lit (Word8 4w)]];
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
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith Xor (WordT W64))
                                                                         [Lit (Word64 0xFFFFFFFF00000000w);
                                                                          App (Arith (Shift Lsl) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v1»)];
                                                                                   Lit (Word64 32w)];
                                                                                Lit (Word64 0xFFFFFFFFw)];
                                                                             Lit (Word64 32w)]]; Lit (Word64 36w)];
                                                                    Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)];
                                                              Lit (Word64 32w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]])];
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
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                               Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                                Lit (Word8 16w)]];
                          Con (SOME (Short «::»))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 15w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                            Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                             Con (SOME (Short «::»))
                               [Lit (Word8 2w);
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
                                                  Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                                         App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 15w);
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                     Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 64w)]];
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 15w);
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                     Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 240w)];
                                         Con (SOME (Short «::»)) [Lit (Word8 1w); Con (SOME (Short «[]»)) []]]]]]]]]])
                (App ListAppend
                   [App ListAppend
                      [If
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0x80000000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 0w)];
                                         Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]]; Lit (Word64 0w)]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 183w);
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
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Xor (WordT W64))
                                                                [Lit (Word64 0xFFFFF00000000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 12w)];
                                                                       Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)]];
                                                              Lit (Word64 44w)]; Lit (Word64 44w)];
                                                        Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Xor (WordT W8))
                                     [Lit (Word8 255w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 16w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Xor (WordT W8))
                                        [Lit (Word8 255w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 24w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 147w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 207w);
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
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 0w)];
                                                                       Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                                           Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 4w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 183w);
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
                                                           Lit (Word64 12w)]; Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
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
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 24w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [Lit (Word8 147w);
                                         Con (SOME (Short «::»))
                                           [Lit (Word8 143w);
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
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 0w)];
                                                                       Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                                           Lit (Word8 0w)]; Lit (Word8 4w)]]; Lit (Word8 15w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 4w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]]);
                       If
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0x80000000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFFFw)]; Lit (Word64 32w)]]; Lit (Word64 0w)]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]]; Lit (Word8 55w)];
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
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Xor (WordT W64))
                                                                [Lit (Word64 0xFFFFF00000000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 44w)];
                                                                       Lit (Word64 0xFFFFFw)]; Lit (Word64 44w)]];
                                                              Lit (Word64 44w)]; Lit (Word64 44w)];
                                                        Lit (Word64 0xF00000000000w)]; Lit (Word64 44w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                                  [App (Arith Xor (WordT W8))
                                     [Lit (Word8 255w);
                                      App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 48w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith Xor (WordT W8))
                                        [Lit (Word8 255w);
                                         App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                           Lit (Word64 56w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                                   [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                    Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                           Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 64w)]];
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
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 32w)];
                                                                       Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                                           Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 36w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                                  Lit (Word8 3w)]; Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)];
                                      Lit (Word8 7w)]]; Lit (Word8 55w)];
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
                                                           Lit (Word64 44w)]; Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 48w)];
                                                  Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 56w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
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
                                                                [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                                 Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                        Lit (Word8 120w)]; Lit (Word8 3w)]]];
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
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v1»)]; Lit (Word64 32w)];
                                                                       Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                                           Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                       [App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                    Lit (Word64 36w)]; Lit (Word64 255w)];
                                                              Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                  Con (SOME (Short «[]»)) []]]]]]]]])];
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
                                                 [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                               Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                                Lit (Word8 16w)]];
                          Con (SOME (Short «::»))
                            [App (Arith And (WordT W8))
                               [Lit (Word8 15w);
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsr) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)];
                                            Lit (Word8 4w)]; Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]];
                             Con (SOME (Short «::»))
                               [Lit (Word8 2w);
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
                                                  Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 51w)];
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
                                         App (Arith Or (WordT W8))
                                           [App (Arith And (WordT W8))
                                              [Lit (Word8 15w);
                                               App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v2»)];
                                                              Lit (Word8 3w)]; Lit (Word8 4w)]; Lit (Word8 3w)];
                                                     Lit (Word8 120w)]; Lit (Word8 3w)]]; Lit (Word8 240w)];
                                         Con (SOME (Short «::»)) [Lit (Word8 1w); Con (SOME (Short «[]»)) []]]]]]]]]]))))) -/
def riscv_enc_const_v : v :=
  Closure (merge_env riscvProg_env (merge_env arm8Prog_env_71 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If
        (App (ast.Test ast.Equal (WordT W64))
          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
            App (ast.Arith ast.Or (WordT W64))
              [App (ast.Arith ast.And (WordT W64))
                  [Lit (Word64 (n2w 4095)),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
                If
                  (App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [Lit (Word64 (n2w 4503599627370496)),
                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                      Lit (Word64 (n2w 11))],
                                  Lit (Word64 (n2w 4095))],
                              Lit (Word64 (n2w 52))]],
                      Lit (Word64 (n2w 4503599627370496))])
                  (Lit (Word64 (n2w 18446744073709547520))) (Lit (Word64 (n2w 0)))]])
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
                                              [Ident («namespace».Short (implode (lit "v2")))],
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
                            Lit (Word8 (n2w 3))]],
                    Lit (Word8 (n2w 96))],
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
                    [Lit (Word64 (n2w 2147483648)),
                      App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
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
                        [Lit (Word64 (n2w 2147483648)),
                          App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
                      Lit (Word64 (n2w 0))]])))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [Lit (Word64 (n2w 8796093022208)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (Word64 (n2w 0))],
                                Lit (Word64 (n2w 4294967295))],
                            Lit (Word64 (n2w 32))]],
                    Lit (Word64 (n2w 0))]])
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
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    Lit (Word8 (n2w 55))],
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
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.Xor (WordT W64))
                                                              [Lit (Word64 (n2w 18446726481523507200)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith ast.And (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
                                                                            Lit (Word64 (n2w 12))],
                                                                        Lit (Word64 (n2w 1048575))],
                                                                    Lit (Word64 (n2w 44))]],
                                                            Lit (Word64 (n2w 44))],
                                                        Lit (Word64 (n2w 44))],
                                                    Lit (Word64 (n2w 263882790666240))],
                                                Lit (Word64 (n2w 44))]]],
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
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 4))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 120))],
                                Lit (Word8 (n2w 3))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Xor (WordT W8))
                          [Lit (Word8 (n2w 255)),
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
                                Lit (Word8 (n2w 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Xor (WordT W8))
                              [Lit (Word8 (n2w 255)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                    Lit (Word8 (n2w 0))]],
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
                                                                      [Ident («namespace».Short (implode (lit "v2")))],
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
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.And (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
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
                                                                      [Ident («namespace».Short (implode (lit "v2")))],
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
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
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
                                                  [Ident («namespace».Short (implode (lit "v2")))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 3))],
                                        Lit (Word8 (n2w 3))],
                                    Lit (Word8 (n2w 8))],
                                Lit (Word8 (n2w 3))],
                            Lit (Word8 (n2w 7))]],
                    Lit (Word8 (n2w 55))],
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
                                                        Lit (Word64 (n2w 12))],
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
                                                  [Ident («namespace».Short (implode (lit "v2")))],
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
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1")))],
                                                    Lit (Word64 (n2w 24))],
                                                Lit (Word64 (n2w 255))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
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
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.And (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v1")))],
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
                                                                      [Ident («namespace».Short (implode (lit "v2")))],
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
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))
          (If
            (App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [Lit (Word64 (n2w 2147483648)),
                        App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))]],
                    Lit (Word64 (n2w 0))]])
            (App ListAppend
              [App ListAppend
                  [If
                      (App (ast.Arith ast.Not BoolT)
                        [App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 8796093022208)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))],
                                          Lit (Word64 (n2w 4294967295))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (Word64 (n2w 0))]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 183)),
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                                        [Lit (Word64 (n2w 18446726481523507200)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word64 (n2w 12))],
                                                                                  Lit (Word64 (n2w 1048575))],
                                                                              Lit (Word64 (n2w 44))]],
                                                                      Lit (Word64 (n2w 44))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 15))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Xor (WordT W8))
                                    [Lit (Word8 (n2w 255)),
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
                                          Lit (Word8 (n2w 0))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Xor (WordT W8))
                                        [Lit (Word8 (n2w 255)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                              Lit (Word8 (n2w 0))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 147)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 207)),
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 4))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 183)),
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
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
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
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1")))],
                                                              Lit (Word64 (n2w 24))],
                                                          Lit (Word64 (n2w 255))],
                                                      Lit (Word64 (n2w 0))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 147)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 143)),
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 4))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                    If
                      (App (ast.Arith ast.Not BoolT)
                        [App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 8796093022208)),
                                  App (ast.Arith ast.Xor (WordT W64))
                                    [Lit (Word64 (n2w 18446744069414584320)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 4294967295))],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word64 (n2w 0))]])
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 7))]],
                              Lit (Word8 (n2w 55))],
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                                        [Lit (Word64 (n2w 18446726481523507200)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsr)
                                                                                          (WordT W64))
                                                                                        [App
                                                                                            (ast.Arith ast.Xor
                                                                                              (WordT W64))
                                                                                            [Lit
                                                                                                (Word64
                                                                                                  (n2w
                                                                                                    18446744069414584320)),
                                                                                              App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.And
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v1")))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                32))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            4294967295))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))]],
                                                                                          Lit (Word64 (n2w 44))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 4503595332403200))],
                                                                              Lit (Word64 (n2w 12))]],
                                                                      Lit (Word64 (n2w 44))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 4))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 120))],
                                          Lit (Word8 (n2w 3))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Xor (WordT W8))
                                    [Lit (Word8 (n2w 255)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Xor (WordT W64))
                                                                    [Lit (Word64 (n2w 18446744069414584320)),
                                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 4294967295))],
                                                                          Lit (Word64 (n2w 32))]],
                                                                  Lit (Word64 (n2w 48))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Xor (WordT W8))
                                        [Lit (Word8 (n2w 255)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.And (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                                        [Lit (Word64 (n2w 18446744069414584320)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 4294967295))],
                                                                              Lit (Word64 (n2w 32))]],
                                                                      Lit (Word64 (n2w 56))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 1095216660480))],
                                                          Lit (Word64 (n2w 32))]]],
                                              Lit (Word8 (n2w 0))]],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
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
                                                                                      (implode (lit "v2")))],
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                            (ast.Arith ast.Xor
                                                                                              (WordT W64))
                                                                                            [Lit
                                                                                                (Word64
                                                                                                  (n2w
                                                                                                    18446744069414584320)),
                                                                                              App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.And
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v1")))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                32))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            4294967295))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))]],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 64424509440))],
                                                                              Lit (Word64 (n2w 32))]]],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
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
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Xor (WordT W64))
                                                                                    [Lit
                                                                                        (Word64
                                                                                          (n2w 18446744069414584320)),
                                                                                      App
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
                                                                                                              "v1")))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))],
                                                                                              Lit
                                                                                                (Word64
                                                                                                  (n2w 4294967295))],
                                                                                          Lit (Word64 (n2w 32))]],
                                                                                  Lit (Word64 (n2w 36))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 1095216660480))],
                                                                      Lit (Word64 (n2w 32))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 7))]],
                              Lit (Word8 (n2w 55))],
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                                        [Lit (Word64 (n2w 18446744069414584320)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 4294967295))],
                                                                              Lit (Word64 (n2w 32))]],
                                                                      Lit (Word64 (n2w 44))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 64424509440))],
                                                          Lit (Word64 (n2w 32))]]],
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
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
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Xor (WordT W64))
                                                                [Lit (Word64 (n2w 18446744069414584320)),
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 4294967295))],
                                                                      Lit (Word64 (n2w 32))]],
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
                                                                [App (ast.Arith ast.Xor (WordT W64))
                                                                    [Lit (Word64 (n2w 18446744069414584320)),
                                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith ast.And (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v1")))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 4294967295))],
                                                                          Lit (Word64 (n2w 32))]],
                                                                  Lit (Word64 (n2w 56))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 1095216660480))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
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
                                                                                  (implode (lit "v2")))],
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                            (ast.Arith ast.Xor
                                                                                              (WordT W64))
                                                                                            [Lit
                                                                                                (Word64
                                                                                                  (n2w
                                                                                                    18446744069414584320)),
                                                                                              App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W64))
                                                                                                [App
                                                                                                    (ast.Arith ast.And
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
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v1")))],
                                                                                                          Lit
                                                                                                            (Word64
                                                                                                              (n2w
                                                                                                                32))],
                                                                                                      Lit
                                                                                                        (Word64
                                                                                                          (n2w
                                                                                                            4294967295))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))]],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 64424509440))],
                                                                              Lit (Word64 (n2w 32))]]],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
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
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App (ast.Arith ast.Xor (WordT W64))
                                                                                    [Lit
                                                                                        (Word64
                                                                                          (n2w 18446744069414584320)),
                                                                                      App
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
                                                                                                              "v1")))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))],
                                                                                              Lit
                                                                                                (Word64
                                                                                                  (n2w 4294967295))],
                                                                                          Lit (Word64 (n2w 32))]],
                                                                                  Lit (Word64 (n2w 36))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 1095216660480))],
                                                                      Lit (Word64 (n2w 32))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])],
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
                                                          [Ident («namespace».Short (implode (lit "v2")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 120))],
                                        Lit (Word8 (n2w 3))]],
                                Lit (Word8 (n2w 16))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.And (WordT W8))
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
                                    Lit (Word8 (n2w 3))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 2)),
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
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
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
                                                                              («namespace».Short (implode (lit "v2")))],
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
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 120))],
                                                        Lit (Word8 (n2w 3))]],
                                                Lit (Word8 (n2w 240))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 1)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]])
            (App ListAppend
              [App ListAppend
                  [If
                      (App (ast.Arith ast.Not BoolT)
                        [App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 8796093022208)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 0))],
                                          Lit (Word64 (n2w 4294967295))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (Word64 (n2w 0))]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 183)),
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                                        [Lit (Word64 (n2w 18446726481523507200)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word64 (n2w 12))],
                                                                                  Lit (Word64 (n2w 1048575))],
                                                                              Lit (Word64 (n2w 44))]],
                                                                      Lit (Word64 (n2w 44))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
                                              Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 4))]],
                                  Lit (Word8 (n2w 15))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Xor (WordT W8))
                                    [Lit (Word8 (n2w 255)),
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
                                          Lit (Word8 (n2w 0))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Xor (WordT W8))
                                        [Lit (Word8 (n2w 255)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                              Lit (Word8 (n2w 0))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 147)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 207)),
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 4))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 183)),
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
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v1")))],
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
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v1")))],
                                                              Lit (Word64 (n2w 24))],
                                                          Lit (Word64 (n2w 255))],
                                                      Lit (Word64 (n2w 0))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 147)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 143)),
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 4))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]),
                    If
                      (App (ast.Arith ast.Not BoolT)
                        [App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 8796093022208)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 4294967295))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (Word64 (n2w 0))]])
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 7))]],
                              Lit (Word8 (n2w 55))],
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                                        [Lit (Word64 (n2w 18446726481523507200)),
                                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word64 (n2w 44))],
                                                                                  Lit (Word64 (n2w 1048575))],
                                                                              Lit (Word64 (n2w 44))]],
                                                                      Lit (Word64 (n2w 44))],
                                                                  Lit (Word64 (n2w 44))],
                                                              Lit (Word64 (n2w 263882790666240))],
                                                          Lit (Word64 (n2w 44))]]],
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 4))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 120))],
                                          Lit (Word8 (n2w 3))]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Xor (WordT W8))
                                    [Lit (Word8 (n2w 255)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                          Lit (Word8 (n2w 0))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith ast.Xor (WordT W8))
                                        [Lit (Word8 (n2w 255)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                              Lit (Word8 (n2w 0))]],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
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
                                                                                      (implode (lit "v2")))],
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [App (FromTo (WordT W64) IntT)
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word64 (n2w 32))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 36))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 3))],
                                                  Lit (Word8 (n2w 3))],
                                              Lit (Word8 (n2w 8))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 7))]],
                              Lit (Word8 (n2w 55))],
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
                                                                  Lit (Word64 (n2w 44))],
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
                                                            [Ident («namespace».Short (implode (lit "v2")))],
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
                                                          Lit (Word64 (n2w 48))],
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
                                                              Lit (Word64 (n2w 56))],
                                                          Lit (Word64 (n2w 255))],
                                                      Lit (Word64 (n2w 0))]]],
                                          Lit (Word8 (n2w 0))],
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
                                                                                  (implode (lit "v2")))],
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
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                [App (FromTo IntT (WordT W8))
                                                                    [App (FromTo (WordT W64) IntT)
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith ast.And (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v1")))],
                                                                                      Lit (Word64 (n2w 32))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2")))],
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
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v1")))],
                                                                              Lit (Word64 (n2w 36))],
                                                                          Lit (Word64 (n2w 255))],
                                                                      Lit (Word64 (n2w 0))]]],
                                                          Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])],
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
                                                          [Ident («namespace».Short (implode (lit "v2")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 4))],
                                                Lit (Word8 (n2w 3))],
                                            Lit (Word8 (n2w 120))],
                                        Lit (Word8 (n2w 3))]],
                                Lit (Word8 (n2w 16))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.And (WordT W8))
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
                                    Lit (Word8 (n2w 3))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 2)),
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
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2")))],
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
                                                                              («namespace».Short (implode (lit "v2")))],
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
                                                                              («namespace».Short (implode (lit "v2")))],
                                                                        Lit (Word8 (n2w 3))],
                                                                    Lit (Word8 (n2w 4))],
                                                                Lit (Word8 (n2w 3))],
                                                            Lit (Word8 (n2w 120))],
                                                        Lit (Word8 (n2w 3))]],
                                                Lit (Word8 (n2w 240))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 1)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]])))))

/- HOL4: riscvProg_env_0 = write «riscv_enc_const» riscv_enc_const_v riscvProg_env -/
def riscvProg_env_0 : sem_env v := write (implode (lit "riscv_enc_const")) riscv_enc_const_v riscvProg_env

/- HOL4: riscv_enc_Skip = riscv_enc (Inst Skip) -/
def riscv_enc_Skip : List (word (Fin 8)) := riscv_enc (Inst Skip)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def riscv_enc_skip_v : v := (HOL.Aux.specPick fun x => LIST_TYPE WORD riscv_enc_Skip x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env riscvProg_env_0 (merge_env arm8Prog_env_71 init_env))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 19)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 19)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]) →
          refs' = [])).val

/- HOL4: riscvProg_env_1 = write «riscv_enc_skip» riscv_enc_skip_v riscvProg_env_0 -/
def riscvProg_env_1 : sem_env v := write (implode (lit "riscv_enc_skip")) riscv_enc_skip_v riscvProg_env_0

/- HOL4: riscv_enc_loc_v =
  Closure (merge_env riscvProg_env_1 (merge_env arm8Prog_env_71 init_env)) «v2»
    (Fun «v1»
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
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 3w)];
                             Lit (Word8 3w)]; Lit (Word8 8w)]; Lit (Word8 3w)]; Lit (Word8 7w)]]; Lit (Word8 23w)];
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
                       Lit (Word8 4w)]];
                 App (Arith And (WordT W8))
                   [Lit (Word8 15w);
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 3w)]; Lit (Word8 4w)];
                             Lit (Word8 3w)]; Lit (Word8 120w)]; Lit (Word8 3w)]]];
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
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                        Lit (Word64 0w)]; Lit (Word64 15w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 4w)]];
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
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 4w)];
                                               Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                Con (SOME (Short «[]»)) []]]]]]]]])) -/
def riscv_enc_loc_v : v :=
  Closure (merge_env riscvProg_env_1 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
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
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word8 (n2w 3))],
                                      Lit (Word8 (n2w 3))],
                                  Lit (Word8 (n2w 3))],
                              Lit (Word8 (n2w 8))],
                          Lit (Word8 (n2w 3))],
                      Lit (Word8 (n2w 7))]],
              Lit (Word8 (n2w 23))],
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
                  App (ast.Arith ast.And (WordT W8))
                    [Lit (Word8 (n2w 15)),
                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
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

/- HOL4: riscvProg_env_2 = write «riscv_enc_loc» riscv_enc_loc_v riscvProg_env_1 -/
def riscvProg_env_2 : sem_env v := write (implode (lit "riscv_enc_loc")) riscv_enc_loc_v riscvProg_env_1

/- HOL4: riscv_enc_call_v =
  Closure (merge_env riscvProg_env_2 (merge_env arm8Prog_env_71 init_env)) «v1»
    (If
       (Log Andalso
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); Lit (Word64 0xFFFFFFFFFFF00000w)];
              App (FromTo IntT (WordT W64)) [Var (Short «v1»)]])
          (App Opapp
             [App Opapp [Var (Long «arm8Prog» (Short «word_le_1»)); App (FromTo IntT (WordT W64)) [Var (Short «v1»)]];
              Lit (Word64 0xFFFFFw)]))
       (Con (SOME (Short «::»))
          [Lit (Word8 239w);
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
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)];
                                                                       Lit (Word64 11w)]; Lit (Word64 4095w)];
                                                                 Lit (Word64 52w)]]; Lit (Word64 0x10000000000000w)])
                                                       (Lit (Word64 0xFFFFFFFFFFFFF000w)) (Lit (Word64 0w))]]]]];
                                      Lit (Word64 12w)]; Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Lit (Word8 4w)]];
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
                      [Lit (Word8 231w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 128w);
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
                                                  Lit (Word64 15w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Lit (Word8 4w)]];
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
def riscv_enc_call_v : v :=
  Closure (merge_env riscvProg_env_2 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v1"))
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
        [Lit (Word8 (n2w 239)),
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
                                              Lit (Word64 (n2w 12))],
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
                        [Lit (Word8 (n2w 231)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 128)),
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
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))

/- HOL4: riscvProg_env_3 = write «riscv_enc_call» riscv_enc_call_v riscvProg_env_2 -/
def riscvProg_env_3 : sem_env v := write (implode (lit "riscv_enc_call")) riscv_enc_call_v riscvProg_env_2

/- HOL4: riscv_enc_jumpcmp_nottest_imm_v =
  Closure (merge_env riscvProg_env_3 (merge_env arm8Prog_env_71 init_env)) «v3»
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
def riscv_enc_jumpcmp_nottest_imm_v : v :=
  Closure (merge_env riscvProg_env_3 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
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

/- HOL4: riscvProg_env_4 = write «riscv_enc_jumpcmp_nottest_imm» riscv_enc_jumpcmp_nottest_imm_v riscvProg_env_3 -/
def riscvProg_env_4 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_nottest_imm")) riscv_enc_jumpcmp_nottest_imm_v riscvProg_env_3

/- HOL4: riscv_enc_jumpcmp_notless_imm_v =
  Closure (merge_env riscvProg_env_4 (merge_env arm8Prog_env_71 init_env)) «v3»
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
                                                     Lit (Word64 52w)]]]; Lit (Word8 0w)]]; Lit (Word8 80w)]];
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
                                         Lit (Word8 7w)]]; Lit (Word8 68w)];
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
def riscv_enc_jumpcmp_notless_imm_v : v :=
  Closure (merge_env riscvProg_env_4 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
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
                                          Lit (Word8 (n2w 80))]],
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
                                      Lit (Word8 (n2w 68))],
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

/- HOL4: riscvProg_env_5 = write «riscv_enc_jumpcmp_notless_imm» riscv_enc_jumpcmp_notless_imm_v riscvProg_env_4 -/
def riscvProg_env_5 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_notless_imm")) riscv_enc_jumpcmp_notless_imm_v riscvProg_env_4

/- HOL4: riscv_enc_jumpcmp_notlower_imm_v =
  Closure (merge_env riscvProg_env_5 (merge_env arm8Prog_env_71 init_env)) «v3»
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
                                                     Lit (Word64 52w)]]]; Lit (Word8 0w)]]; Lit (Word8 112w)]];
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
                                         Lit (Word8 7w)]]; Lit (Word8 100w)];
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
def riscv_enc_jumpcmp_notlower_imm_v : v :=
  Closure (merge_env riscvProg_env_5 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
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
                                          Lit (Word8 (n2w 112))]],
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
                                      Lit (Word8 (n2w 100))],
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

/- HOL4: riscvProg_env_6 = write «riscv_enc_jumpcmp_notlower_imm» riscv_enc_jumpcmp_notlower_imm_v riscvProg_env_5 -/
def riscvProg_env_6 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_notlower_imm")) riscv_enc_jumpcmp_notlower_imm_v riscvProg_env_5

/- HOL4: riscv_enc_jumpcmp_notequal_imm_v =
  Closure (merge_env riscvProg_env_6 (merge_env arm8Prog_env_71 init_env)) «v3»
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
                                                     Lit (Word64 52w)]]]; Lit (Word8 0w)]]; Lit (Word8 16w)]];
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
                                         Lit (Word8 7w)]]; Lit (Word8 4w)];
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
def riscv_enc_jumpcmp_notequal_imm_v : v :=
  Closure (merge_env riscvProg_env_6 (merge_env arm8Prog_env_71 init_env)) (implode (lit "v3"))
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
                                          Lit (Word8 (n2w 16))]],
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
                                      Lit (Word8 (n2w 4))],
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

/- HOL4: riscvProg_env_7 = write «riscv_enc_jumpcmp_notequal_imm» riscv_enc_jumpcmp_notequal_imm_v riscvProg_env_6 -/
def riscvProg_env_7 : sem_env v :=
  write (implode (lit "riscv_enc_jumpcmp_notequal_imm")) riscv_enc_jumpcmp_notequal_imm_v riscvProg_env_6

end riscvProg
