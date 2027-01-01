import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Arm7Prog
import CakeML.Compiler.Encoders.Arm7.Arm7Target
import CakeML.Compiler.Encoders.Asm.Asm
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
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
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

/- HOL4: word_le_v =
  Closure (merge_env empty_env (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (App (Test (Compare Leq) IntT)
          [Let (SOME «x»)
             (App (FromTo (WordT W64) IntT) [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)]])
             (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 2147483648)]) (Var (Short «x»))
                (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 4294967296)]));
           Let (SOME «x»)
             (App (FromTo (WordT W64) IntT) [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 32w)]])
             (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 2147483648)]) (Var (Short «x»))
                (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 4294967296)]))])) -/
def word_le_v : v :=
  Closure (merge_env empty_env (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App (ast.Test (Compare Leq) IntT)
        [Let (some (implode (lit "x")))
            (App (FromTo (WordT W64) IntT)
              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 32))]])
            (If
              (App (ast.Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 2147483648))])
              (Ident («namespace».Short (implode (lit "x"))))
              (App (ast.Arith ast.Sub IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 4294967296))])),
          Let (some (implode (lit "x")))
            (App (FromTo (WordT W64) IntT)
              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 32))]])
            (If
              (App (ast.Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 2147483648))])
              (Ident («namespace».Short (implode (lit "x"))))
              (App (ast.Arith ast.Sub IntT)
                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 4294967296))]))]))

/- HOL4: arm7Prog_env = write «word_le» word_le_v empty_env -/
def arm7Prog_env : sem_env v := write (implode (lit "word_le")) word_le_v empty_env

/- HOL4: encodearmimmediate_v =
  Closure (merge_env arm7Prog_env (merge_env ag32Prog_env_72 init_env)) «v1»
    (If
       (App (Test Equal (WordT W64))
          [App (Arith (Shift Lsl) (WordT W64))
             [App (Arith And (WordT W64))
                [Lit (Word64 0xFFFFFF00000000w);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)]; Lit (Word64 32w)]];
              Lit (Word64 8w)]; Lit (Word64 0w)])
       (Con (SOME (Short «Some»))
          [App (Arith (Shift Lsl) (WordT W64))
             [App (Arith And (WordT W64)) [Lit (Word64 0xFF00000000w); Var (Short «v1»)]; Lit (Word64 20w)]])
       (If
          (App (Test Equal (WordT W64))
             [App (Arith (Shift Lsl) (WordT W64))
                [App (Arith And (WordT W64))
                   [Lit (Word64 0xFFFFFF00000000w);
                    App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 38w)]; Lit (Word64 32w)]];
                 Lit (Word64 8w)]; Lit (Word64 0w)])
          (Con (SOME (Short «Some»))
             [App (Arith Or (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith And (WordT W64))
                      [Lit (Word64 0x300000000w);
                       App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 62w)]; Lit (Word64 32w)]];
                    Lit (Word64 20w)];
                 App (Arith Or (WordT W64))
                   [App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith And (WordT W64)) [Lit (Word64 0x3F00000000w); Var (Short «v1»)]; Lit (Word64 20w)];
                       Lit (Word64 2w)]; Lit (Word64 0x1000000000000000w)]]])
          (If
             (App (Test Equal (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (Arith And (WordT W64))
                      [Lit (Word64 0xFFFFFF00000000w);
                       App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 36w)]; Lit (Word64 32w)]];
                    Lit (Word64 8w)]; Lit (Word64 0w)])
             (Con (SOME (Short «Some»))
                [App (Arith Or (WordT W64))
                   [App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0xF00000000w);
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)]; Lit (Word64 32w)]];
                       Lit (Word64 20w)];
                    App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64)) [Lit (Word64 0xF00000000w); Var (Short «v1»)];
                             Lit (Word64 20w)]; Lit (Word64 4w)]; Lit (Word64 0x2000000000000000w)]]])
             (If
                (App (Test Equal (WordT W64))
                   [App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0xFFFFFF00000000w);
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 34w)]; Lit (Word64 32w)]];
                       Lit (Word64 8w)]; Lit (Word64 0w)])
                (Con (SOME (Short «Some»))
                   [App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0x3F00000000w);
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 58w)];
                                Lit (Word64 32w)]]; Lit (Word64 20w)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64)) [Lit (Word64 0x300000000w); Var (Short «v1»)];
                                Lit (Word64 20w)]; Lit (Word64 6w)]; Lit (Word64 0x3000000000000000w)]]])
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith And (WordT W64)) [Lit (Word64 0xFFFFFF00000000w); Var (Short «v1»)];
                          Lit (Word64 8w)]; Lit (Word64 0w)])
                   (Con (SOME (Short «Some»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFF00000000w);
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 56w)];
                                   Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0x4000000000000000w)]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0x300000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 62w)];
                                      Lit (Word64 32w)]]; Lit (Word64 8w)];
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64)) [Lit (Word64 0x3FFFFF00000000w); Var (Short «v1»)];
                                   Lit (Word64 8w)]; Lit (Word64 2w)]]; Lit (Word64 0w)])
                      (Con (SOME (Short «Some»))
                         [App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 54w)];
                                      Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0x5000000000000000w)]])
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                         Lit (Word64 32w)]]; Lit (Word64 8w)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64)) [Lit (Word64 0xFFFFF00000000w); Var (Short «v1»)];
                                      Lit (Word64 8w)]; Lit (Word64 4w)]]; Lit (Word64 0w)])
                         (Con (SOME (Short «Some»))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 52w)];
                                         Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0x6000000000000000w)]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x3F00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 58w)];
                                            Lit (Word64 32w)]]; Lit (Word64 8w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0x3FFFF00000000w); Var (Short «v1»)];
                                         Lit (Word64 8w)]; Lit (Word64 6w)]]; Lit (Word64 0w)])
                            (Con (SOME (Short «Some»))
                               [App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 50w)];
                                            Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0x7000000000000000w)]])
                            (If
                               (App (Test Equal (WordT W64))
                                  [App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 56w)];
                                               Lit (Word64 32w)]]; Lit (Word64 8w)];
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64)) [Lit (Word64 0xFFFF00000000w); Var (Short «v1»)];
                                            Lit (Word64 8w)]; Lit (Word64 8w)]]; Lit (Word64 0w)])
                               (Con (SOME (Short «Some»))
                                  [App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 48w)];
                                               Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0x8000000000000000w)]])
                               (If
                                  (App (Test Equal (WordT W64))
                                     [App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0x3FF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 54w)]; Lit (Word64 32w)]];
                                            Lit (Word64 8w)];
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0x3FFF00000000w); Var (Short «v1»)]; Lit (Word64 8w)];
                                            Lit (Word64 10w)]]; Lit (Word64 0w)])
                                  (Con (SOME (Short «Some»))
                                     [App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v1»); Lit (Word64 46w)]; Lit (Word64 32w)]];
                                            Lit (Word64 20w)]; Lit (Word64 0x9000000000000000w)]])
                                  (If
                                     (App (Test Equal (WordT W64))
                                        [App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 52w)]; Lit (Word64 32w)]];
                                               Lit (Word64 8w)];
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 0xFFF00000000w); Var (Short «v1»)]; Lit (Word64 8w)];
                                               Lit (Word64 12w)]]; Lit (Word64 0w)])
                                     (Con (SOME (Short «Some»))
                                        [App (Arith Or (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [Var (Short «v1»); Lit (Word64 44w)]; Lit (Word64 32w)]];
                                               Lit (Word64 20w)]; Lit (Word64 0xA000000000000000w)]])
                                     (If
                                        (App (Test Equal (WordT W64))
                                           [App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 0x3FFF00000000w);
                                                     App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 50w)]; Lit (Word64 32w)]];
                                                  Lit (Word64 8w)];
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 0x3FF00000000w); Var (Short «v1»)]; Lit (Word64 8w)];
                                                  Lit (Word64 14w)]]; Lit (Word64 0w)])
                                        (Con (SOME (Short «Some»))
                                           [App (Arith Or (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [Lit (Word64 0xFF00000000w);
                                                     App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [Var (Short «v1»); Lit (Word64 42w)]; Lit (Word64 32w)]];
                                                  Lit (Word64 20w)]; Lit (Word64 0xB000000000000000w)]])
                                        (If
                                           (App (Test Equal (WordT W64))
                                              [App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 0xFFFF00000000w);
                                                        App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 48w)]; Lit (Word64 32w)]];
                                                     Lit (Word64 8w)];
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0xFF00000000w); Var (Short «v1»)];
                                                        Lit (Word64 8w)]; Lit (Word64 16w)]]; Lit (Word64 0w)])
                                           (Con (SOME (Short «Some»))
                                              [App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [Lit (Word64 0xFF00000000w);
                                                        App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [Var (Short «v1»); Lit (Word64 40w)]; Lit (Word64 32w)]];
                                                     Lit (Word64 20w)]; Lit (Word64 0xC000000000000000w)]])
                                           (If
                                              (App (Test Equal (WordT W64))
                                                 [App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0x3FFFF00000000w);
                                                           App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [Var (Short «v1»); Lit (Word64 46w)]; Lit (Word64 32w)]];
                                                        Lit (Word64 8w)];
                                                     App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 0x3F00000000w); Var (Short «v1»)];
                                                           Lit (Word64 8w)]; Lit (Word64 18w)]]; Lit (Word64 0w)])
                                              (Con (SOME (Short «Some»))
                                                 [App (Arith Or (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [Lit (Word64 0xFF00000000w);
                                                           App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [Var (Short «v1»); Lit (Word64 38w)]; Lit (Word64 32w)]];
                                                        Lit (Word64 20w)]; Lit (Word64 0xD000000000000000w)]])
                                              (If
                                                 (App (Test Equal (WordT W64))
                                                    [App (Arith Or (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 0xFFFFF00000000w);
                                                              App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [Var (Short «v1»); Lit (Word64 44w)];
                                                                 Lit (Word64 32w)]]; Lit (Word64 8w)];
                                                        App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 0xF00000000w); Var (Short «v1»)];
                                                              Lit (Word64 8w)]; Lit (Word64 20w)]]; Lit (Word64 0w)])
                                                 (Con (SOME (Short «Some»))
                                                    [App (Arith Or (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [Lit (Word64 0xFF00000000w);
                                                              App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [Var (Short «v1»); Lit (Word64 36w)];
                                                                 Lit (Word64 32w)]]; Lit (Word64 20w)];
                                                        Lit (Word64 0xE000000000000000w)]])
                                                 (If
                                                    (App (Test Equal (WordT W64))
                                                       [App (Arith Or (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 0x3FFFFF00000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [Var (Short «v1»); Lit (Word64 42w)];
                                                                    Lit (Word64 32w)]]; Lit (Word64 8w)];
                                                           App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [Lit (Word64 0x300000000w); Var (Short «v1»)];
                                                                 Lit (Word64 8w)]; Lit (Word64 22w)]]; Lit (Word64 0w)])
                                                    (Con (SOME (Short «Some»))
                                                       [App (Arith Or (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (Arith And (WordT W64))
                                                                [Lit (Word64 0xFF00000000w);
                                                                 App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [Var (Short «v1»); Lit (Word64 34w)];
                                                                    Lit (Word64 32w)]]; Lit (Word64 20w)];
                                                           Lit (Word64 0xF000000000000000w)]])
                                                    (Con (SOME (Short «None»)) []))))))))))))))))) -/
def encodearmimmediate_v : v :=
  Closure (merge_env arm7Prog_env (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (If
      (App (ast.Test ast.Equal (WordT W64))
        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
            [App (ast.Arith ast.And (WordT W64))
                [Lit (Word64 (n2w 72057589742960640)),
                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 40))],
                      Lit (Word64 (n2w 32))]],
              Lit (Word64 (n2w 8))],
          Lit (Word64 (n2w 0))])
      (Con (some («namespace».Short (implode (lit "Some"))))
        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
            [App (ast.Arith ast.And (WordT W64))
                [Lit (Word64 (n2w 1095216660480)), Ident («namespace».Short (implode (lit "v1")))],
              Lit (Word64 (n2w 20))]])
      (If
        (App (ast.Test ast.Equal (WordT W64))
          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
              [App (ast.Arith ast.And (WordT W64))
                  [Lit (Word64 (n2w 72057589742960640)),
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 38))],
                        Lit (Word64 (n2w 32))]],
                Lit (Word64 (n2w 8))],
            Lit (Word64 (n2w 0))])
        (Con (some («namespace».Short (implode (lit "Some"))))
          [App (ast.Arith ast.Or (WordT W64))
              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [Lit (Word64 (n2w 12884901888)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 62))],
                            Lit (Word64 (n2w 32))]],
                    Lit (Word64 (n2w 20))],
                App (ast.Arith ast.Or (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [Lit (Word64 (n2w 270582939648)), Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word64 (n2w 20))],
                        Lit (Word64 (n2w 2))],
                    Lit (Word64 (n2w 1152921504606846976))]]])
        (If
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (ast.Arith ast.And (WordT W64))
                    [Lit (Word64 (n2w 72057589742960640)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 36))],
                          Lit (Word64 (n2w 32))]],
                  Lit (Word64 (n2w 8))],
              Lit (Word64 (n2w 0))])
          (Con (some («namespace».Short (implode (lit "Some"))))
            [App (ast.Arith ast.Or (WordT W64))
                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [Lit (Word64 (n2w 64424509440)),
                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                              Lit (Word64 (n2w 32))]],
                      Lit (Word64 (n2w 20))],
                  App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 64424509440)), Ident («namespace».Short (implode (lit "v1")))],
                              Lit (Word64 (n2w 20))],
                          Lit (Word64 (n2w 4))],
                      Lit (Word64 (n2w 2305843009213693952))]]])
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [Lit (Word64 (n2w 72057589742960640)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 34))],
                            Lit (Word64 (n2w 32))]],
                    Lit (Word64 (n2w 8))],
                Lit (Word64 (n2w 0))])
            (Con (some («namespace».Short (implode (lit "Some"))))
              [App (ast.Arith ast.Or (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 270582939648)),
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 58))],
                                Lit (Word64 (n2w 32))]],
                        Lit (Word64 (n2w 20))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 12884901888)), Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word64 (n2w 20))],
                            Lit (Word64 (n2w 6))],
                        Lit (Word64 (n2w 3458764513820540928))]]])
            (If
              (App (ast.Test ast.Equal (WordT W64))
                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [Lit (Word64 (n2w 72057589742960640)), Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 8))],
                  Lit (Word64 (n2w 0))])
              (Con (some («namespace».Short (implode (lit "Some"))))
                [App (ast.Arith ast.Or (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 1095216660480)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 56))],
                                  Lit (Word64 (n2w 32))]],
                          Lit (Word64 (n2w 20))],
                      Lit (Word64 (n2w 4611686018427387904))]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [Lit (Word64 (n2w 12884901888)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 62))],
                                    Lit (Word64 (n2w 32))]],
                            Lit (Word64 (n2w 8))],
                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 18014394214514688)),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word64 (n2w 8))],
                            Lit (Word64 (n2w 2))]],
                    Lit (Word64 (n2w 0))])
                (Con (some («namespace».Short (implode (lit "Some"))))
                  [App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [Lit (Word64 (n2w 1095216660480)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 54))],
                                    Lit (Word64 (n2w 32))]],
                            Lit (Word64 (n2w 20))],
                        Lit (Word64 (n2w 5764607523034234880))]])
                (If
                  (App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.Or (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 64424509440)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (Word64 (n2w 8))],
                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 4503595332403200)),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Lit (Word64 (n2w 8))],
                              Lit (Word64 (n2w 4))]],
                      Lit (Word64 (n2w 0))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [App (ast.Arith ast.Or (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 1095216660480)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 52))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (Word64 (n2w 20))],
                          Lit (Word64 (n2w 6917529027641081856))]])
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 270582939648)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 58))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 8))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 1125895611875328)),
                                        Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (Word64 (n2w 8))],
                                Lit (Word64 (n2w 6))]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [App (ast.Arith ast.Or (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 50))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 20))],
                            Lit (Word64 (n2w 8070450532247928832))]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 56))],
                                          Lit (Word64 (n2w 32))]],
                                  Lit (Word64 (n2w 8))],
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 281470681743360)),
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Lit (Word64 (n2w 8))],
                                  Lit (Word64 (n2w 8))]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "Some"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 48))],
                                          Lit (Word64 (n2w 32))]],
                                  Lit (Word64 (n2w 20))],
                              Lit (Word64 (n2w 9223372036854775808))]])
                      (If
                        (App (ast.Test ast.Equal (WordT W64))
                          [App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 4393751543808)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 54))],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 8))],
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 70364449210368)),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Lit (Word64 (n2w 8))],
                                    Lit (Word64 (n2w 10))]],
                            Lit (Word64 (n2w 0))])
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 1095216660480)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 46))],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 20))],
                                Lit (Word64 (n2w 10376293541461622784))]])
                        (If
                          (App (ast.Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 17587891077120)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 52))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 8))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 17587891077120)),
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Lit (Word64 (n2w 8))],
                                      Lit (Word64 (n2w 12))]],
                              Lit (Word64 (n2w 0))])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 1095216660480)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 44))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 20))],
                                  Lit (Word64 (n2w 11529215046068469760))]])
                          (If
                            (App (ast.Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 70364449210368)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                    Lit (Word64 (n2w 50))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 8))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 4393751543808)),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Lit (Word64 (n2w 8))],
                                        Lit (Word64 (n2w 14))]],
                                Lit (Word64 (n2w 0))])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                    Lit (Word64 (n2w 42))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 20))],
                                    Lit (Word64 (n2w 12682136550675316736))]])
                            (If
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Or (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 281470681743360)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 48))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 8))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 8))],
                                          Lit (Word64 (n2w 16))]],
                                  Lit (Word64 (n2w 0))])
                              (Con (some («namespace».Short (implode (lit "Some"))))
                                [App (ast.Arith ast.Or (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 1095216660480)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (Word64 (n2w 40))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 20))],
                                      Lit (Word64 (n2w 13835058055282163712))]])
                              (If
                                (App (ast.Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 1125895611875328)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (Word64 (n2w 46))],
                                                    Lit (Word64 (n2w 32))]],
                                            Lit (Word64 (n2w 8))],
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 270582939648)),
                                                    Ident («namespace».Short (implode (lit "v1")))],
                                                Lit (Word64 (n2w 8))],
                                            Lit (Word64 (n2w 18))]],
                                    Lit (Word64 (n2w 0))])
                                (Con (some («namespace».Short (implode (lit "Some"))))
                                  [App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 1095216660480)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (Word64 (n2w 38))],
                                                    Lit (Word64 (n2w 32))]],
                                            Lit (Word64 (n2w 20))],
                                        Lit (Word64 (n2w 14987979559889010688))]])
                                (If
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Or (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 4503595332403200)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Lit (Word64 (n2w 44))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 8))],
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 64424509440)),
                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 8))],
                                              Lit (Word64 (n2w 20))]],
                                      Lit (Word64 (n2w 0))])
                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                    [App (ast.Arith ast.Or (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Lit (Word64 (n2w 36))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 20))],
                                          Lit (Word64 (n2w 16140901064495857664))]])
                                  (If
                                    (App (ast.Test ast.Equal (WordT W64))
                                      [App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 18014394214514688)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 42))],
                                                        Lit (Word64 (n2w 32))]],
                                                Lit (Word64 (n2w 8))],
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 12884901888)),
                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                    Lit (Word64 (n2w 8))],
                                                Lit (Word64 (n2w 22))]],
                                        Lit (Word64 (n2w 0))])
                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                      [App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 1095216660480)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (Word64 (n2w 34))],
                                                        Lit (Word64 (n2w 32))]],
                                                Lit (Word64 (n2w 20))],
                                            Lit (Word64 (n2w 17293822569102704640))]])
                                    (Con (some («namespace».Short (implode (lit "None")))) [])))))))))))))))))

/- HOL4: arm7Prog_env_0 = write «encodearmimmediate» encodearmimmediate_v arm7Prog_env -/
def arm7Prog_env_0 : sem_env v := write (implode (lit "encodearmimmediate")) encodearmimmediate_v arm7Prog_env

/- HOL4: arm7_enc_const_v =
  Closure (merge_env arm7Prog_env_0 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v3»
       (Mat
          (App Opapp
             [Var (Short «encodearmimmediate»);
              App (Arith (Shift Lsl) (WordT W64)) [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
          [(Pcon (SOME (Short «None»)) [],
            Mat
              (App Opapp
                 [Var (Short «encodearmimmediate»);
                  App (Arith Xor (WordT W64))
                    [Lit (Word64 0xFFFFFFFF00000000w);
                     App (Arith (Shift Lsl) (WordT W64))
                       [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]]])
              [(Pcon (SOME (Short «None»)) [],
                Con (SOME (Short «::»))
                  [Lit (Word8 0w);
                   Con (SOME (Short «::»))
                     [App (Arith (Shift Lsl) (WordT W8))
                        [App (Arith (Shift Lsr) (WordT W8))
                           [App (Arith And (WordT W8))
                              [App (Arith (Shift Lsl) (WordT W8))
                                 [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 240w)];
                            Lit (Word8 4w)]; Lit (Word8 4w)];
                      Con (SOME (Short «::»))
                        [Lit (Word8 159w);
                         Con (SOME (Short «::»))
                           [Lit (Word8 229w);
                            Con (SOME (Short «::»))
                              [Lit (Word8 0w);
                               Con (SOME (Short «::»))
                                 [Lit (Word8 0w);
                                  Con (SOME (Short «::»))
                                    [Lit (Word8 0w);
                                     Con (SOME (Short «::»))
                                       [Lit (Word8 234w);
                                        Con (SOME (Short «::»))
                                          [App (Arith (Shift Lsl) (WordT W8))
                                             [App (FromTo IntT (WordT W8))
                                                [App (FromTo (WordT W64) IntT)
                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                      [App (Arith And (WordT W64))
                                                         [App (Arith (Shift Lsl) (WordT W64))
                                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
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
                                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                      Lit (Word64 32w)]; Lit (Word64 40w)];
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
                                                                     [App (Arith (Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                           [Var (Short «v3»)]; Lit (Word64 32w)];
                                                                      Lit (Word64 48w)]; Lit (Word64 32w)];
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
                                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                                           [App (FromTo IntT (WordT W64))
                                                                              [Var (Short «v3»)]; Lit (Word64 32w)];
                                                                         Lit (Word64 56w)]; Lit (Word64 32w)];
                                                                   Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                                       Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]]]]]]]]]);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                Con (SOME (Short «::»))
                  [App (Arith (Shift Lsl) (WordT W8))
                     [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                           [App (Arith (Shift Lsr) (WordT W64))
                              [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFF0000000000000w)];
                               Lit (Word64 52w)]]]; Lit (Word8 0w)];
                   Con (SOME (Short «::»))
                     [App (Arith Or (WordT W8))
                        [App (Arith (Shift Lsl) (WordT W8))
                           [App (Arith (Shift Lsr) (WordT W8))
                              [App (Arith And (WordT W8))
                                 [App (Arith (Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 240w)];
                               Lit (Word8 4w)]; Lit (Word8 4w)];
                         App (Arith (Shift Lsl) (WordT W8))
                           [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                 [App (Arith (Shift Lsr) (WordT W64))
                                    [App (Arith And (WordT W64))
                                       [App (Arith (Shift Lsl) (WordT W64))
                                          [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                           Lit (Word64 52w)]; Lit (Word64 0xF0000000000000w)]; Lit (Word64 52w)]]];
                            Lit (Word8 0w)]];
                      Con (SOME (Short «::»))
                        [Lit (Word8 224w); Con (SOME (Short «::»)) [Lit (Word8 227w); Con (SOME (Short «[]»)) []]]]])]);
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Con (SOME (Short «::»))
              [App (Arith (Shift Lsl) (WordT W8))
                 [App (FromTo IntT (WordT W8))
                    [App (FromTo (WordT W64) IntT)
                       [App (Arith (Shift Lsr) (WordT W64))
                          [App (Arith And (WordT W64)) [Var (Short «v2»); Lit (Word64 0xFF0000000000000w)];
                           Lit (Word64 52w)]]]; Lit (Word8 0w)];
               Con (SOME (Short «::»))
                 [App (Arith Or (WordT W8))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (Arith (Shift Lsr) (WordT W8))
                          [App (Arith And (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 240w)];
                           Lit (Word8 4w)]; Lit (Word8 4w)];
                     App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]; Lit (Word64 0xF0000000000000w)]; Lit (Word64 52w)]]];
                        Lit (Word8 0w)]];
                  Con (SOME (Short «::»))
                    [Lit (Word8 160w); Con (SOME (Short «::»)) [Lit (Word8 227w); Con (SOME (Short «[]»)) []]]]])])) -/
def arm7_enc_const_v : v :=
  Closure (merge_env arm7Prog_env_0 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
            App (ast.Arith (ast.Shift Lsl) (WordT W64))
              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))], Lit (Word64 (n2w 32))]])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
                  App (ast.Arith ast.Xor (WordT W64))
                    [Lit (Word64 (n2w 18446744069414584320)),
                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                          Lit (Word64 (n2w 32))]]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 4))],
                                      Lit (Word8 (n2w 240))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 4))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 159)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 229)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (Word8 (n2w 0)),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (Word8 (n2w 234)),
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith ast.And (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))],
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
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsr)
                                                                                      (WordT W64))
                                                                                    [App
                                                                                        (ast.Arith (ast.Shift Lsl)
                                                                                          (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v3")))],
                                                                                          Lit (Word64 (n2w 32))],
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
                                                                                                (FromTo IntT
                                                                                                  (WordT W64))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3")))],
                                                                                              Lit (Word64 (n2w 32))],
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
                                                                                                    (FromTo IntT
                                                                                                      (WordT W64))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v3")))],
                                                                                                  Lit
                                                                                                    (Word64 (n2w 32))],
                                                                                              Lit (Word64 (n2w 56))],
                                                                                          Lit (Word64 (n2w 32))],
                                                                                      Lit (Word64 (n2w 1095216660480))],
                                                                                  Lit (Word64 (n2w 32))]]],
                                                                      Lit (Word8 (n2w 0))],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]]]]]]]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v1"))),
                                          Lit (Word64 (n2w 1148417904979476480))],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v4")))],
                                              Lit (Word8 (n2w 4))],
                                          Lit (Word8 (n2w 240))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1"))),
                                                          Lit (Word64 (n2w 60))],
                                                      Lit (Word64 (n2w 52))],
                                                  Lit (Word64 (n2w 67553994410557440))],
                                              Lit (Word64 (n2w 52))]]],
                                  Lit (Word8 (n2w 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 224)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 227)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Lit (Word64 (n2w 1148417904979476480))],
                                Lit (Word64 (n2w 52))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                        Lit (Word8 (n2w 4))],
                                    Lit (Word8 (n2w 240))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v2"))),
                                                    Lit (Word64 (n2w 60))],
                                                Lit (Word64 (n2w 52))],
                                            Lit (Word64 (n2w 67553994410557440))],
                                        Lit (Word64 (n2w 52))]]],
                            Lit (Word8 (n2w 0))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 160)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 227)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]))

/- HOL4: arm7Prog_env_1 = write «arm7_enc_const» arm7_enc_const_v arm7Prog_env_0 -/
def arm7Prog_env_1 : sem_env v := write (implode (lit "arm7_enc_const")) arm7_enc_const_v arm7Prog_env_0

/- HOL4: arm7_enc_Skip = arm7_enc (Inst Skip) -/
def arm7_enc_Skip : List (word (Fin 8)) := arm7_enc (Inst Skip)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm7_enc_skip_v : v := (HOL.Aux.specPick fun x => LIST_TYPE WORD arm7_enc_Skip x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env arm7Prog_env_1 (merge_env ag32Prog_env_72 init_env))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 160)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 160)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]) →
          refs' = [])).val

/- HOL4: arm7Prog_env_2 = write «arm7_enc_skip» arm7_enc_skip_v arm7Prog_env_1 -/
def arm7Prog_env_2 : sem_env v := write (implode (lit "arm7_enc_skip")) arm7_enc_skip_v arm7Prog_env_1

/- HOL4: arm7Prog_env_3 =
  write_cons «Thumbee» (1,TypeStamp «Thumbee» 70 4)
    (write_cons «Thumb2» (1,TypeStamp «Thumb2» 70 3)
       (write_cons «Thumb» (1,TypeStamp «Thumb» 70 2)
          (write_cons «Badcode» (1,TypeStamp «Badcode» 70 1)
             (write_cons «Arm» (1,TypeStamp «Arm» 70 0) arm7Prog_env_2)))) -/
def arm7Prog_env_3 : sem_env v :=
  write_cons (implode (lit "Thumbee")) (1, TypeStamp (implode (lit "Thumbee")) 70 4)
    (write_cons (implode (lit "Thumb2")) (1, TypeStamp (implode (lit "Thumb2")) 70 3)
      (write_cons (implode (lit "Thumb")) (1, TypeStamp (implode (lit "Thumb")) 70 2)
        (write_cons (implode (lit "Badcode")) (1, TypeStamp (implode (lit "Badcode")) 70 1)
          (write_cons (implode (lit "Arm")) (1, TypeStamp (implode (lit "Arm")) 70 0) arm7Prog_env_2))))

/- HOL4: list_bind_v =
  Closure (merge_env arm7Prog_env_3 (merge_env ag32Prog_env_72 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [Var (Long «List» (Short «concat»));
           App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v1»)]; Var (Short «v2»)]])) -/
def list_bind_v : v :=
  Closure (merge_env arm7Prog_env_3 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Ident («namespace».Short (implode (lit "v1")))],
              Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: arm7Prog_env_4 = write «list_bind» list_bind_v arm7Prog_env_3 -/
def arm7Prog_env_4 : sem_env v := write (implode (lit "list_bind")) list_bind_v arm7Prog_env_3

/- HOL4: arm7_enc_loc_v =
  Closure (merge_env arm7Prog_env_4 (merge_env ag32Prog_env_72 init_env)) «v18»
    (Fun «v17»
       (If
          (App Opapp
             [App Opapp [Var (Short «word_le»); Lit (Word64 0x800000000w)];
              App (Arith (Shift Lsl) (WordT W64)) [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)]])
          (App Opapp
             [App Opapp
                [Var (Short «list_bind»);
                 If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                     Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF800000000w)];
                                               Lit (Word64 56w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)]; Lit (Word8 0w)]])
                   (Con (SOME (Short «::»))
                      [Con NONE
                         [Lit (Word8 240w);
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)];
                                            Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 56w)]; Lit (Word64 32w)]];
                                Lit (Word64 20w)]; Lit (Word64 0x4000000000000000w)]];
                       Con (SOME (Short «::»))
                         [Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)];
                                               Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 48w)]; Lit (Word64 32w)]];
                                   Lit (Word64 20w)]; Lit (Word64 0x8000000000000000w)]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                     Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF800000000w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 20w)];
                                   Lit (Word64 0xC000000000000000w)]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)];
                                            Lit (Word64 0xFFFFFFF800000000w)]]; Lit (Word64 20w)]];
                                Con (SOME (Short «[]»)) []]]]])
                   (If
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF800000000w)];
                                                  Lit (Word64 48w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)]; Lit (Word8 0w)]])
                      (Con (SOME (Short «::»))
                         [Con NONE
                            [Lit (Word8 240w);
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)];
                                               Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 48w)]; Lit (Word64 32w)]];
                                   Lit (Word64 20w)]; Lit (Word64 0x8000000000000000w)]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                     Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF800000000w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 20w)];
                                   Lit (Word64 0xC000000000000000w)]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)];
                                            Lit (Word64 0xFFFFFFF800000000w)]]; Lit (Word64 20w)]];
                                Con (SOME (Short «[]»)) []]]])
                      (If
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF800000000w)];
                                                     Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)]; Lit (Word8 0w)]])
                         (Con (SOME (Short «::»))
                            [Con NONE
                               [Lit (Word8 240w);
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                     Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF800000000w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 20w)];
                                   Lit (Word64 0xC000000000000000w)]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)];
                                            Lit (Word64 0xFFFFFFF800000000w)]]; Lit (Word64 20w)]];
                                Con (SOME (Short «[]»)) []]])
                         (Con (SOME (Short «::»))
                            [Con NONE
                               [Lit (Word8 240w);
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v17»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF800000000w)]]; Lit (Word64 20w)]];
                             Con (SOME (Short «[]»)) []])))];
              Fun «v8»
                (Mat
                   (Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «Arm»))
                          [App (Arith Or (WordT W64))
                             [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 20w)];
                              App (Arith Or (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (FromTo IntT (WordT W64))
                                            [App (FromTo (WordT W8) IntT) [Var (Short «v2»)]]; Lit (Word64 4w)];
                                       Lit (Word64 32w)]; Lit (Word64 16w)];
                                 App (Arith Or (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                               [App (FromTo (WordT W8) IntT)
                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)]]];
                                             Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                    Lit (Word64 0xE280000000000000w)]]]])])
                   [(Pcon (SOME (Short «Arm»)) [Pvar «v3»],
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64)) [Lit (Word64 0xFF00000000w); Var (Short «v3»)];
                                    Lit (Word64 32w)]]]; Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [Lit (Word64 0xFF00000000w);
                                          App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 40w)];
                                             Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [Lit (Word64 0xFF00000000w);
                                             App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 48w)];
                                                Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                              Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [Var (Short «v3»); Lit (Word64 56w)]; Lit (Word64 32w)]];
                                             Lit (Word64 32w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Thumb»)) [Pvar «v5»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Thumb2»)) [Pvar «v6»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Thumbee»)) [Pvar «v7»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])])
          (App Opapp
             [App Opapp
                [Var (Short «list_bind»);
                 If
                   (App (Arith Not BoolT)
                      [App (Test Equal (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (Arith Mul IntT)
                                                          [Lit (IntLit 4294967295);
                                                           App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                                    Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                     Lit (Word64 32w)]; Lit (Word64 0x800000000w)]; Lit (Word64 56w)];
                                            Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 0w)]])
                   (Con (SOME (Short «::»))
                      [Con NONE
                         [Lit (Word8 240w);
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (Arith Mul IntT)
                                                    [Lit (IntLit 4294967295);
                                                     App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                              Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)];
                                            Lit (Word64 0x800000000w)]; Lit (Word64 56w)]; Lit (Word64 32w)]];
                                Lit (Word64 20w)]; Lit (Word64 0x4000000000000000w)]];
                       Con (SOME (Short «::»))
                         [Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 0x800000000w)]; Lit (Word64 48w)];
                                         Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0x8000000000000000w)]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (Arith Mul IntT)
                                                          [Lit (IntLit 4294967295);
                                                           App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                                    Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                     Lit (Word64 32w)]; Lit (Word64 0x800000000w)]; Lit (Word64 40w)];
                                            Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0xC000000000000000w)]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (Arith Mul IntT)
                                                    [Lit (IntLit 4294967295);
                                                     App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                              Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)];
                                            Lit (Word64 0x800000000w)]]; Lit (Word64 20w)]]; Con (SOME (Short «[]»)) []]]]])
                   (If
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64))
                                                          [App (Arith Mul IntT)
                                                             [Lit (IntLit 4294967295);
                                                              App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith (Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                                       Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                        Lit (Word64 32w)]; Lit (Word64 0x800000000w)]; Lit (Word64 48w)];
                                               Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 0w)]])
                      (Con (SOME (Short «::»))
                         [Con NONE
                            [Lit (Word8 240w);
                             App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Add (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 0x800000000w)]; Lit (Word64 48w)];
                                         Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0x8000000000000000w)]];
                          Con (SOME (Short «::»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (Arith Mul IntT)
                                                          [Lit (IntLit 4294967295);
                                                           App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                                    Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                     Lit (Word64 32w)]; Lit (Word64 0x800000000w)]; Lit (Word64 40w)];
                                            Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0xC000000000000000w)]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (Arith Mul IntT)
                                                    [Lit (IntLit 4294967295);
                                                     App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                              Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)];
                                            Lit (Word64 0x800000000w)]]; Lit (Word64 20w)]]; Con (SOME (Short «[]»)) []]]])
                      (If
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (Arith Mul IntT)
                                                                [Lit (IntLit 4294967295);
                                                                 App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith (Shift Lsl) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v17»)]; Lit (Word64 32w)];
                                                                       Lit (Word64 32w)]]]]; Lit (Word64 32w)];
                                                        Lit (Word64 0x800000000w)]; Lit (Word64 40w)]; Lit (Word64 32w)]];
                                            Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 0w)]])
                         (Con (SOME (Short «::»))
                            [Con NONE
                               [Lit (Word8 240w);
                                App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Add (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (Arith Mul IntT)
                                                          [Lit (IntLit 4294967295);
                                                           App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                                    Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                     Lit (Word64 32w)]; Lit (Word64 0x800000000w)]; Lit (Word64 40w)];
                                            Lit (Word64 32w)]]; Lit (Word64 20w)]; Lit (Word64 0xC000000000000000w)]];
                             Con (SOME (Short «::»))
                               [Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xFF00000000w);
                                         App (Arith Add (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (Arith Mul IntT)
                                                    [Lit (IntLit 4294967295);
                                                     App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                              Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)];
                                            Lit (Word64 0x800000000w)]]; Lit (Word64 20w)]]; Con (SOME (Short «[]»)) []]])
                         (Con (SOME (Short «::»))
                            [Con NONE
                               [Lit (Word8 240w);
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFF00000000w);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [Lit (IntLit 4294967295);
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v17»)];
                                                           Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)];
                                         Lit (Word64 0x800000000w)]]; Lit (Word64 20w)]]; Con (SOME (Short «[]»)) []])))];
              Fun «v16»
                (Mat
                   (Mat (Var (Short «v16»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Con (SOME (Short «Arm»))
                          [App (Arith Or (WordT W64))
                             [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v9»); Lit (Word64 20w)];
                              App (Arith Or (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (FromTo IntT (WordT W64))
                                            [App (FromTo (WordT W8) IntT) [Var (Short «v10»)]]; Lit (Word64 4w)];
                                       Lit (Word64 32w)]; Lit (Word64 16w)];
                                 App (Arith Or (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                               [App (FromTo (WordT W8) IntT)
                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                     [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 4w)]]];
                                             Lit (Word64 4w)]; Lit (Word64 32w)]; Lit (Word64 12w)];
                                    Lit (Word64 0xE240000000000000w)]]]])])
                   [(Pcon (SOME (Short «Arm»)) [Pvar «v11»],
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64)) [Lit (Word64 0xFF00000000w); Var (Short «v11»)];
                                    Lit (Word64 32w)]]]; Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [Lit (Word64 0xFF00000000w);
                                          App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v11»); Lit (Word64 40w)];
                                             Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [Lit (Word64 0xFF00000000w);
                                             App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [Var (Short «v11»); Lit (Word64 48w)]; Lit (Word64 32w)]];
                                          Lit (Word64 32w)]]]; Lit (Word8 0w)];
                              Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [Var (Short «v11»); Lit (Word64 56w)]; Lit (Word64 32w)]];
                                             Lit (Word64 32w)]]]; Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Badcode»)) [Pvar «v12»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Thumb»)) [Pvar «v13»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Thumb2»)) [Pvar «v14»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Thumbee»)) [Pvar «v15»],
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w);
                           Con (SOME (Short «::»))
                             [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])]))) -/
def arm7_enc_loc_v : v :=
  Closure (merge_env arm7Prog_env_4 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v18"))
    (Fun (implode (lit "v17"))
      (If
        (App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 34359738368))],
            App (ast.Arith (ast.Shift Lsl) (WordT W64))
              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v17")))], Lit (Word64 (n2w 32))]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "list_bind"))),
                If
                  (App (ast.Arith ast.Not BoolT)
                    [App (ast.Test ast.Equal (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 1095216660480)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v17")))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 18446744039349813248))],
                                                      Lit (Word64 (n2w 56))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Lit (Word8 (n2w 0))]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Lit (Word8 (n2w 240)),
                          App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v17")))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 18446744039349813248))],
                                              Lit (Word64 (n2w 56))],
                                          Lit (Word64 (n2w 32))]],
                                  Lit (Word64 (n2w 20))],
                              Lit (Word64 (n2w 4611686018427387904))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                  Lit (Word8 (n2w 4))],
                              App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 1095216660480)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v17")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 18446744039349813248))],
                                                  Lit (Word64 (n2w 48))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 20))],
                                  Lit (Word64 (n2w 9223372036854775808))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                      Lit (Word8 (n2w 4))],
                                  App (ast.Arith ast.Or (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 1095216660480)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v17")))],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 18446744039349813248))],
                                                      Lit (Word64 (n2w 40))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 20))],
                                      Lit (Word64 (n2w 13835058055282163712))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                          Lit (Word8 (n2w 4))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 1095216660480)),
                                              App (ast.Arith ast.Add (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v17")))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 18446744039349813248))]],
                                          Lit (Word64 (n2w 20))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                  (If
                    (App (ast.Arith ast.Not BoolT)
                      [App (ast.Test ast.Equal (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 1095216660480)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v17")))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 18446744039349813248))],
                                                        Lit (Word64 (n2w 48))],
                                                    Lit (Word64 (n2w 32))]],
                                            Lit (Word64 (n2w 32))]]],
                                Lit (Word8 (n2w 0))],
                            Lit (Word8 (n2w 0))]])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 1095216660480)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v17")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 18446744039349813248))],
                                                Lit (Word64 (n2w 48))],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 20))],
                                Lit (Word64 (n2w 9223372036854775808))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                    Lit (Word8 (n2w 4))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v17")))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 18446744039349813248))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 20))],
                                    Lit (Word64 (n2w 13835058055282163712))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                        Lit (Word8 (n2w 4))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v17")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744039349813248))]],
                                        Lit (Word64 (n2w 20))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (If
                      (App (ast.Arith ast.Not BoolT)
                        [App (ast.Test ast.Equal (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v17")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744039349813248))],
                                                          Lit (Word64 (n2w 40))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 0))]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Lit (Word8 (n2w 240)),
                              App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 1095216660480)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v17")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 18446744039349813248))],
                                                  Lit (Word64 (n2w 40))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 20))],
                                  Lit (Word64 (n2w 13835058055282163712))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                      Lit (Word8 (n2w 4))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 1095216660480)),
                                          App (ast.Arith ast.Add (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v17")))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 18446744039349813248))]],
                                      Lit (Word64 (n2w 20))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Lit (Word8 (n2w 240)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v17")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744039349813248))]],
                                  Lit (Word64 (n2w 20))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []])))],
            Fun (implode (lit "v8"))
              (Mat
                (Mat (Ident («namespace».Short (implode (lit "v8"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Arm"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 20))],
                              App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [App (FromTo (WordT W8) IntT)
                                                    [Ident («namespace».Short (implode (lit "v2")))]],
                                              Lit (Word64 (n2w 4))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 16))],
                                  App (ast.Arith ast.Or (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v18")))],
                                                              Lit (Word8 (n2w 4))]]],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 12))],
                                      Lit (Word64 (n2w 16321045049590677504))]]]])])
                [(Pcon (some («namespace».Short (implode (lit "Arm")))) [Pvar (implode (lit "v3"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 1095216660480)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3"))),
                                                        Lit (Word64 (n2w 40))],
                                                    Lit (Word64 (n2w 32))]],
                                            Lit (Word64 (n2w 32))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 1095216660480)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3"))),
                                                            Lit (Word64 (n2w 48))],
                                                        Lit (Word64 (n2w 32))]],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                                Lit (Word64 (n2w 56))],
                                                            Lit (Word64 (n2w 32))]],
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
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Thumb")))) [Pvar (implode (lit "v5"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Thumb2")))) [Pvar (implode (lit "v6"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Thumbee")))) [Pvar (implode (lit "v7"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])])
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "list_bind"))),
                If
                  (App (ast.Arith ast.Not BoolT)
                    [App (ast.Test ast.Equal (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 1095216660480)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (FromTo IntT (WordT W64))
                                                                [App (ast.Arith ast.Mul IntT)
                                                                    [Lit (IntLit (int_of_num 4294967295)),
                                                                      App (FromTo (WordT W64) IntT)
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v17")))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 32))]]]],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 34359738368))],
                                                      Lit (Word64 (n2w 56))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
                          Lit (Word8 (n2w 0))]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Lit (Word8 (n2w 240)),
                          App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [App (ast.Arith ast.Mul IntT)
                                                            [Lit (IntLit (int_of_num 4294967295)),
                                                              App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v17")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 32))]]]],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 34359738368))],
                                              Lit (Word64 (n2w 56))],
                                          Lit (Word64 (n2w 32))]],
                                  Lit (Word64 (n2w 20))],
                              Lit (Word64 (n2w 4611686018427387904))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                  Lit (Word8 (n2w 4))],
                              App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 1095216660480)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [App (ast.Arith ast.Mul IntT)
                                                                [Lit (IntLit (int_of_num 4294967295)),
                                                                  App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v17")))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 32))]]]],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 34359738368))],
                                                  Lit (Word64 (n2w 48))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 20))],
                                  Lit (Word64 (n2w 9223372036854775808))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                      Lit (Word8 (n2w 4))],
                                  App (ast.Arith ast.Or (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 1095216660480)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Add (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (FromTo IntT (WordT W64))
                                                                [App (ast.Arith ast.Mul IntT)
                                                                    [Lit (IntLit (int_of_num 4294967295)),
                                                                      App (FromTo (WordT W64) IntT)
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                                [App (FromTo IntT (WordT W64))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v17")))],
                                                                                  Lit (Word64 (n2w 32))],
                                                                              Lit (Word64 (n2w 32))]]]],
                                                              Lit (Word64 (n2w 32))],
                                                          Lit (Word64 (n2w 34359738368))],
                                                      Lit (Word64 (n2w 40))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 20))],
                                      Lit (Word64 (n2w 13835058055282163712))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                          Lit (Word8 (n2w 4))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 1095216660480)),
                                              App (ast.Arith ast.Add (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [App (ast.Arith ast.Mul IntT)
                                                            [Lit (IntLit (int_of_num 4294967295)),
                                                              App (FromTo (WordT W64) IntT)
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v17")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 32))]]]],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 34359738368))]],
                                          Lit (Word64 (n2w 20))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                  (If
                    (App (ast.Arith ast.Not BoolT)
                      [App (ast.Test ast.Equal (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 1095216660480)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.Add (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [App (ast.Arith ast.Mul IntT)
                                                                      [Lit (IntLit (int_of_num 4294967295)),
                                                                        App (FromTo (WordT W64) IntT)
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl)
                                                                                    (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v17")))],
                                                                                    Lit (Word64 (n2w 32))],
                                                                                Lit (Word64 (n2w 32))]]]],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 34359738368))],
                                                        Lit (Word64 (n2w 48))],
                                                    Lit (Word64 (n2w 32))]],
                                            Lit (Word64 (n2w 32))]]],
                                Lit (Word8 (n2w 0))],
                            Lit (Word8 (n2w 0))]])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Lit (Word8 (n2w 240)),
                            App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 1095216660480)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.Add (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v17")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 34359738368))],
                                                Lit (Word64 (n2w 48))],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 20))],
                                Lit (Word64 (n2w 9223372036854775808))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                    Lit (Word8 (n2w 4))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.Add (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [App (ast.Arith ast.Mul IntT)
                                                                  [Lit (IntLit (int_of_num 4294967295)),
                                                                    App (FromTo (WordT W64) IntT)
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v17")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 32))]]]],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 34359738368))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 20))],
                                    Lit (Word64 (n2w 13835058055282163712))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                        Lit (Word8 (n2w 4))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (ast.Arith ast.Mul IntT)
                                                          [Lit (IntLit (int_of_num 4294967295)),
                                                            App (FromTo (WordT W64) IntT)
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v17")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 32))]]]],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 34359738368))]],
                                        Lit (Word64 (n2w 20))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])
                    (If
                      (App (ast.Arith ast.Not BoolT)
                        [App (ast.Test ast.Equal (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [App (ast.Arith ast.Mul IntT)
                                                                        [Lit (IntLit (int_of_num 4294967295)),
                                                                          App (FromTo (WordT W64) IntT)
                                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                                [App
                                                                                    (ast.Arith (ast.Shift Lsl)
                                                                                      (WordT W64))
                                                                                    [App (FromTo IntT (WordT W64))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v17")))],
                                                                                      Lit (Word64 (n2w 32))],
                                                                                  Lit (Word64 (n2w 32))]]]],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 34359738368))],
                                                          Lit (Word64 (n2w 40))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 0))]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Lit (Word8 (n2w 240)),
                              App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 1095216660480)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.Add (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [App (ast.Arith ast.Mul IntT)
                                                                [Lit (IntLit (int_of_num 4294967295)),
                                                                  App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v17")))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 32))]]]],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 34359738368))],
                                                  Lit (Word64 (n2w 40))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 20))],
                                  Lit (Word64 (n2w 13835058055282163712))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v18")))],
                                      Lit (Word8 (n2w 4))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 1095216660480)),
                                          App (ast.Arith ast.Add (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (ast.Arith ast.Mul IntT)
                                                        [Lit (IntLit (int_of_num 4294967295)),
                                                          App (FromTo (WordT W64) IntT)
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v17")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 32))]]]],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 34359738368))]],
                                      Lit (Word64 (n2w 20))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [Lit (Word8 (n2w 240)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [App (ast.Arith ast.Mul IntT)
                                                    [Lit (IntLit (int_of_num 4294967295)),
                                                      App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v17")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 32))]]]],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 34359738368))]],
                                  Lit (Word64 (n2w 20))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []])))],
            Fun (implode (lit "v16"))
              (Mat
                (Mat (Ident («namespace».Short (implode (lit "v16"))))
                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      Con (some («namespace».Short (implode (lit "Arm"))))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [Ident («namespace».Short (implode (lit "v9"))), Lit (Word64 (n2w 20))],
                              App (ast.Arith ast.Or (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [App (FromTo (WordT W8) IntT)
                                                    [Ident («namespace».Short (implode (lit "v10")))]],
                                              Lit (Word64 (n2w 4))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 16))],
                                  App (ast.Arith ast.Or (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT)
                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                            [App (FromTo IntT (WordT W8))
                                                                [Ident («namespace».Short (implode (lit "v18")))],
                                                              Lit (Word8 (n2w 4))]]],
                                                  Lit (Word64 (n2w 4))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 12))],
                                      Lit (Word64 (n2w 16303030651081195520))]]]])])
                [(Pcon (some («namespace».Short (implode (lit "Arm")))) [Pvar (implode (lit "v11"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 1095216660480)),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [Lit (Word64 (n2w 1095216660480)),
                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v11"))),
                                                        Lit (Word64 (n2w 40))],
                                                    Lit (Word64 (n2w 32))]],
                                            Lit (Word64 (n2w 32))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [Lit (Word64 (n2w 1095216660480)),
                                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v11"))),
                                                            Lit (Word64 (n2w 48))],
                                                        Lit (Word64 (n2w 32))]],
                                                Lit (Word64 (n2w 32))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v11"))),
                                                                Lit (Word64 (n2w 56))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v12"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Thumb")))) [Pvar (implode (lit "v13"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Thumb2")))) [Pvar (implode (lit "v14"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Short (implode (lit "Thumbee")))) [Pvar (implode (lit "v15"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 0)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])])])))

/- HOL4: arm7Prog_env_5 = write «arm7_enc_loc» arm7_enc_loc_v arm7Prog_env_4 -/
def arm7Prog_env_5 : sem_env v := write (implode (lit "arm7_enc_loc")) arm7_enc_loc_v arm7Prog_env_4

/- HOL4: arm7_enc_call_v =
  Closure (merge_env arm7Prog_env_5 (merge_env ag32Prog_env_72 init_env)) «v1»
    (If
       (Log Andalso
          (App Opapp
             [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
              App (Arith Add (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                 Lit (Word64 0xFFFFFFF800000000w)]])
          (Log Andalso
             (App Opapp
                [App Opapp
                   [Var (Short «word_le»);
                    App (Arith Add (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                       Lit (Word64 0xFFFFFFF800000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
             (App (Test Equal (WordT W64))
                [App (Arith Add (WordT W64))
                   [App (Arith (Shift Lsl) (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                    Lit (Word64 0xFFFFFFF800000000w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64))
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4);
                          App (Arith (Div RoundDown) IntT)
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 32w)]]; Lit (IntLit 4)]]];
                    Lit (Word64 32w)]])))
       (Con (SOME (Short «::»))
          [App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                   [App (Arith (Shift Lsr) (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0xFF00000000w);
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 34w)]; Lit (Word64 32w)]];
                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
           Con (SOME (Short «::»))
             [App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0xFF00000000w);
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 42w)]; Lit (Word64 32w)]];
                          Lit (Word64 32w)]]]; Lit (Word8 0w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFF00000000w);
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 50w)]; Lit (Word64 32w)]];
                             Lit (Word64 32w)]]]; Lit (Word8 0w)];
                 Con (SOME (Short «::»)) [Lit (Word8 235w); Con (SOME (Short «[]»)) []]]]])
       (Con (SOME (Short «::»))
          [Lit (Word8 0w);
           Con (SOME (Short «::»))
             [Lit (Word8 0w);
              Con (SOME (Short «::»))
                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])) -/
def arm7_enc_call_v : v :=
  Closure (merge_env arm7Prog_env_5 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (If
      (Log Andalso
        (App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 18302628885633695744))],
            App (ast.Arith ast.Add (WordT W64))
              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 32))],
                Lit (Word64 (n2w 18446744039349813248))]])
        (Log Andalso
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_le"))),
                  App (ast.Arith ast.Add (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                          Lit (Word64 (n2w 32))],
                      Lit (Word64 (n2w 18446744039349813248))]],
              Lit (Word64 (n2w 144115170895986688))])
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith ast.Add (WordT W64))
                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 32))],
                  Lit (Word64 (n2w 18446744039349813248))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64))
                    [App (ast.Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 4)),
                          App (ast.Arith (ast.Div RoundDown) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744039349813248))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (IntLit (int_of_num 4))]]],
                  Lit (Word64 (n2w 32))]])))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 1095216660480)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744039349813248))],
                                      Lit (Word64 (n2w 34))],
                                  Lit (Word64 (n2w 32))]],
                          Lit (Word64 (n2w 32))]]],
              Lit (Word8 (n2w 0))],
          Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 1095216660480)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.Add (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 18446744039349813248))],
                                          Lit (Word64 (n2w 42))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (Word64 (n2w 32))]]],
                  Lit (Word8 (n2w 0))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 18446744039349813248))],
                                              Lit (Word64 (n2w 50))],
                                          Lit (Word64 (n2w 32))]],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 235)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 0)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: arm7Prog_env_6 = write «arm7_enc_call» arm7_enc_call_v arm7Prog_env_5 -/
def arm7Prog_env_6 : sem_env v := write (implode (lit "arm7_enc_call")) arm7_enc_call_v arm7Prog_env_5

/- HOL4: arm7_enc_jumpcmp_nottest_imm_v =
  Closure (merge_env arm7Prog_env_6 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 16w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 26w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_nottest_imm_v : v :=
  Closure (merge_env arm7Prog_env_6 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 16))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 227)),
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 26)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_7 = write «arm7_enc_jumpcmp_nottest_imm» arm7_enc_jumpcmp_nottest_imm_v arm7Prog_env_6 -/
def arm7Prog_env_7 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_nottest_imm")) arm7_enc_jumpcmp_nottest_imm_v arm7Prog_env_6

/- HOL4: arm7_enc_jumpcmp_notless_imm_v =
  Closure (merge_env arm7Prog_env_7 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 80w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 170w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_notless_imm_v : v :=
  Closure (merge_env arm7Prog_env_7 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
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
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 170)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_8 = write «arm7_enc_jumpcmp_notless_imm» arm7_enc_jumpcmp_notless_imm_v arm7Prog_env_7 -/
def arm7Prog_env_8 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_notless_imm")) arm7_enc_jumpcmp_notless_imm_v arm7Prog_env_7

/- HOL4: arm7_enc_jumpcmp_notlower_imm_v =
  Closure (merge_env arm7Prog_env_8 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 80w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 42w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_notlower_imm_v : v :=
  Closure (merge_env arm7Prog_env_8 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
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
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 42)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_9 = write «arm7_enc_jumpcmp_notlower_imm» arm7_enc_jumpcmp_notlower_imm_v arm7Prog_env_8 -/
def arm7Prog_env_9 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_notlower_imm")) arm7_enc_jumpcmp_notlower_imm_v arm7Prog_env_8

/- HOL4: arm7_enc_jumpcmp_notequal_imm_v =
  Closure (merge_env arm7Prog_env_9 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 80w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 26w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_notequal_imm_v : v :=
  Closure (merge_env arm7Prog_env_9 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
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
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 26)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_10 = write «arm7_enc_jumpcmp_notequal_imm» arm7_enc_jumpcmp_notequal_imm_v arm7Prog_env_9 -/
def arm7Prog_env_10 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_notequal_imm")) arm7_enc_jumpcmp_notequal_imm_v arm7Prog_env_9

/- HOL4: arm7_enc_jumpcmp_test_imm_v =
  Closure (merge_env arm7Prog_env_10 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 16w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 10w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_test_imm_v : v :=
  Closure (merge_env arm7Prog_env_10 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 16))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 227)),
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 10)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_11 = write «arm7_enc_jumpcmp_test_imm» arm7_enc_jumpcmp_test_imm_v arm7Prog_env_10 -/
def arm7Prog_env_11 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_test_imm")) arm7_enc_jumpcmp_test_imm_v arm7Prog_env_10

/- HOL4: arm7_enc_jumpcmp_less_imm_v =
  Closure (merge_env arm7Prog_env_11 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 80w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 186w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_less_imm_v : v :=
  Closure (merge_env arm7Prog_env_11 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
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
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 186)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_12 = write «arm7_enc_jumpcmp_less_imm» arm7_enc_jumpcmp_less_imm_v arm7Prog_env_11 -/
def arm7Prog_env_12 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_less_imm")) arm7_enc_jumpcmp_less_imm_v arm7Prog_env_11

/- HOL4: arm7_enc_jumpcmp_lower_imm_v =
  Closure (merge_env arm7Prog_env_12 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 80w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 58w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_lower_imm_v : v :=
  Closure (merge_env arm7Prog_env_12 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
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
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 58)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_13 = write «arm7_enc_jumpcmp_lower_imm» arm7_enc_jumpcmp_lower_imm_v arm7Prog_env_12 -/
def arm7Prog_env_13 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_lower_imm")) arm7_enc_jumpcmp_lower_imm_v arm7Prog_env_12

/- HOL4: arm7_enc_jumpcmp_equal_imm_v =
  Closure (merge_env arm7Prog_env_13 (merge_env ag32Prog_env_72 init_env)) «v4»
    (Fun «v2»
       (Fun «v3»
          (Mat
             (App Opapp
                [Var (Short «encodearmimmediate»);
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)]])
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
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64))
                                   [Lit (Word64 0xF0000000000000w);
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 60w)];
                                       Lit (Word64 52w)]]; Lit (Word64 52w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith Or (WordT W8))
                          [App (Arith (Shift Lsr) (WordT W8))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                           Lit (Word8 80w)];
                        Con (SOME (Short «::»))
                          [Lit (Word8 227w);
                           If
                             (Log Andalso
                                (Log Andalso
                                   (App Opapp
                                      [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                       App (Arith Add (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                          Lit (Word64 0xFFFFFFF400000000w)]])
                                   (App Opapp
                                      [App Opapp
                                         [Var (Short «word_le»);
                                          App (Arith Add (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                             Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)]))
                                (App (Test Equal (WordT W64))
                                   [App (Arith Add (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                       Lit (Word64 0xFFFFFFF400000000w)];
                                    App (Arith (Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (Arith Mul IntT)
                                            [Lit (IntLit 4);
                                             App (Arith (Div RoundDown) IntT)
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]]))
                             (Con (SOME (Short «::»))
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                         [App (Arith (Shift Lsr) (WordT W64))
                                            [App (Arith And (WordT W64))
                                               [Lit (Word64 0xFF00000000w);
                                                App (Arith (Shift Lsl) (WordT W64))
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith Add (WordT W64))
                                                        [App (Arith (Shift Lsl) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                            Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                      Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                    Lit (Word8 0w)];
                                 Con (SOME (Short «::»))
                                   [App (Arith (Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                         [App (FromTo (WordT W64) IntT)
                                            [App (Arith (Shift Lsr) (WordT W64))
                                               [App (Arith And (WordT W64))
                                                  [Lit (Word64 0xFF00000000w);
                                                   App (Arith (Shift Lsl) (WordT W64))
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith Add (WordT W64))
                                                           [App (Arith (Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                               Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                         Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                       Lit (Word8 0w)];
                                    Con (SOME (Short «::»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith And (WordT W64))
                                                     [Lit (Word64 0xFF00000000w);
                                                      App (Arith (Shift Lsl) (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith Add (WordT W64))
                                                              [App (Arith (Shift Lsl) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                  Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                            Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                          Lit (Word8 0w)];
                                       Con (SOME (Short «::»)) [Lit (Word8 10w); Con (SOME (Short «[]»)) []]]]])
                             (Con (SOME (Short «::»))
                                [Lit (Word8 0w);
                                 Con (SOME (Short «::»))
                                   [Lit (Word8 0w);
                                    Con (SOME (Short «::»))
                                      [Lit (Word8 0w);
                                       Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]])]))) -/
def arm7_enc_jumpcmp_equal_imm_v : v :=
  Closure (merge_env arm7Prog_env_13 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "encodearmimmediate"))),
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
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
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 67553994410557440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 60))],
                                              Lit (Word64 (n2w 52))]],
                                      Lit (Word64 (n2w 52))]]],
                          Lit (Word8 (n2w 0))],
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
                              If
                                (Log Andalso
                                  (Log Andalso
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            Lit (Word64 (n2w 18302628885633695744))],
                                        App (ast.Arith ast.Add (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 18446744022169944064))]])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "word_le"))),
                                            App (ast.Arith ast.Add (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v3")))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 18446744022169944064))]],
                                        Lit (Word64 (n2w 144115170895986688))]))
                                  (App (ast.Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (ast.Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 4)),
                                                  App (ast.Arith (ast.Div RoundDown) IntT)
                                                    [App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v3")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (IntLit (int_of_num 4))]]],
                                          Lit (Word64 (n2w 32))]]))
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [Lit (Word64 (n2w 1095216660480)),
                                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.Add (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 18446744022169944064))],
                                                                Lit (Word64 (n2w 34))],
                                                            Lit (Word64 (n2w 32))]],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [Lit (Word64 (n2w 1095216660480)),
                                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith ast.Add (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 18446744022169944064))],
                                                                    Lit (Word64 (n2w 42))],
                                                                Lit (Word64 (n2w 32))]],
                                                        Lit (Word64 (n2w 32))]]],
                                            Lit (Word8 (n2w 0))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [Lit (Word64 (n2w 1095216660480)),
                                                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.Add (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 32))],
                                                                            Lit (Word64 (n2w 18446744022169944064))],
                                                                        Lit (Word64 (n2w 50))],
                                                                    Lit (Word64 (n2w 32))]],
                                                            Lit (Word64 (n2w 32))]]],
                                                Lit (Word8 (n2w 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 10)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                                (Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 0)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 0)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 0)),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (Word8 (n2w 0)),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])])))

/- HOL4: arm7Prog_env_14 = write «arm7_enc_jumpcmp_equal_imm» arm7_enc_jumpcmp_equal_imm_v arm7Prog_env_13 -/
def arm7Prog_env_14 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_equal_imm")) arm7_enc_jumpcmp_equal_imm_v arm7Prog_env_13

/- HOL4: arm7_enc_jumpcmp_nottest_reg_v =
  Closure (merge_env arm7Prog_env_14 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 16w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 26w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_nottest_reg_v : v :=
  Closure (merge_env arm7Prog_env_14 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 16))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 26)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_15 = write «arm7_enc_jumpcmp_nottest_reg» arm7_enc_jumpcmp_nottest_reg_v arm7Prog_env_14 -/
def arm7Prog_env_15 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_nottest_reg")) arm7_enc_jumpcmp_nottest_reg_v arm7Prog_env_14

/- HOL4: arm7_enc_jumpcmp_notless_reg_v =
  Closure (merge_env arm7Prog_env_15 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 80w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 170w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_notless_reg_v : v :=
  Closure (merge_env arm7Prog_env_15 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 80))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 170)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_16 = write «arm7_enc_jumpcmp_notless_reg» arm7_enc_jumpcmp_notless_reg_v arm7Prog_env_15 -/
def arm7Prog_env_16 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_notless_reg")) arm7_enc_jumpcmp_notless_reg_v arm7Prog_env_15

/- HOL4: arm7_enc_jumpcmp_notlower_reg_v =
  Closure (merge_env arm7Prog_env_16 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 80w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 42w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_notlower_reg_v : v :=
  Closure (merge_env arm7Prog_env_16 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 80))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 42)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_17 = write «arm7_enc_jumpcmp_notlower_reg» arm7_enc_jumpcmp_notlower_reg_v arm7Prog_env_16 -/
def arm7Prog_env_17 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_notlower_reg")) arm7_enc_jumpcmp_notlower_reg_v arm7Prog_env_16

/- HOL4: arm7_enc_jumpcmp_notequal_reg_v =
  Closure (merge_env arm7Prog_env_17 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 80w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 26w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_notequal_reg_v : v :=
  Closure (merge_env arm7Prog_env_17 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 80))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 26)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_18 = write «arm7_enc_jumpcmp_notequal_reg» arm7_enc_jumpcmp_notequal_reg_v arm7Prog_env_17 -/
def arm7Prog_env_18 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_notequal_reg")) arm7_enc_jumpcmp_notequal_reg_v arm7Prog_env_17

/- HOL4: arm7_enc_jumpcmp_test_reg_v =
  Closure (merge_env arm7Prog_env_18 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 16w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 10w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_test_reg_v : v :=
  Closure (merge_env arm7Prog_env_18 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 16))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 10)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_19 = write «arm7_enc_jumpcmp_test_reg» arm7_enc_jumpcmp_test_reg_v arm7Prog_env_18 -/
def arm7Prog_env_19 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_test_reg")) arm7_enc_jumpcmp_test_reg_v arm7Prog_env_18

/- HOL4: arm7_enc_jumpcmp_less_reg_v =
  Closure (merge_env arm7Prog_env_19 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 80w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 186w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_less_reg_v : v :=
  Closure (merge_env arm7Prog_env_19 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 80))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 186)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_20 = write «arm7_enc_jumpcmp_less_reg» arm7_enc_jumpcmp_less_reg_v arm7Prog_env_19 -/
def arm7Prog_env_20 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_less_reg")) arm7_enc_jumpcmp_less_reg_v arm7Prog_env_19

/- HOL4: arm7_enc_jumpcmp_lower_reg_v =
  Closure (merge_env arm7Prog_env_20 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 80w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 58w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_lower_reg_v : v :=
  Closure (merge_env arm7Prog_env_20 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 80))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 58)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_21 = write «arm7_enc_jumpcmp_lower_reg» arm7_enc_jumpcmp_lower_reg_v arm7Prog_env_20 -/
def arm7Prog_env_21 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_lower_reg")) arm7_enc_jumpcmp_lower_reg_v arm7Prog_env_20

/- HOL4: arm7_enc_jumpcmp_equal_reg_v =
  Closure (merge_env arm7Prog_env_21 (merge_env ag32Prog_env_72 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
                 Lit (Word8 4w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                       Lit (Word8 80w)];
                    Con (SOME (Short «::»))
                      [Lit (Word8 225w);
                       If
                         (Log Andalso
                            (App Opapp
                               [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
                                App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF400000000w)]])
                            (Log Andalso
                               (App Opapp
                                  [App Opapp
                                     [Var (Short «word_le»);
                                      App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF400000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
                               (App (Test Equal (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF400000000w)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4);
                                            App (Arith (Div RoundDown) IntT)
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 32w)]]; Lit (IntLit 4)]]]; Lit (Word64 32w)]])))
                         (Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xFF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Add (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                        Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                  Lit (Word64 34w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0xFF00000000w);
                                               App (Arith (Shift Lsl) (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Add (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                           Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                     Lit (Word64 42w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [Lit (Word64 0xFF00000000w);
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Add (WordT W64))
                                                          [App (Arith (Shift Lsl) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v2»)];
                                                              Lit (Word64 32w)]; Lit (Word64 0xFFFFFFF400000000w)];
                                                        Lit (Word64 50w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 10w); Con (SOME (Short «[]»)) []]]]])
                         (Con (SOME (Short «::»))
                            [Lit (Word8 0w);
                             Con (SOME (Short «::»))
                               [Lit (Word8 0w);
                                Con (SOME (Short «::»))
                                  [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]]]))) -/
def arm7_enc_jumpcmp_equal_reg_v : v :=
  Closure (merge_env arm7Prog_env_21 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Lit (Word8 (n2w 80))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 225)),
                        If
                          (Log Andalso
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "word_le"))),
                                    Lit (Word64 (n2w 18302628885633695744))],
                                App (ast.Arith ast.Add (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 18446744022169944064))]])
                            (Log Andalso
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "word_le"))),
                                      App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v2")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744022169944064))]],
                                  Lit (Word64 (n2w 144115170895986688))])
                              (App (ast.Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.Add (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 18446744022169944064))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (ast.Arith ast.Mul IntT)
                                            [Lit (IntLit (int_of_num 4)),
                                              App (ast.Arith (ast.Div RoundDown) IntT)
                                                [App (FromTo (WordT W64) IntT)
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (IntLit (int_of_num 4))]]],
                                      Lit (Word64 (n2w 32))]])))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [Lit (Word64 (n2w 1095216660480)),
                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Add (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v2")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 18446744022169944064))],
                                                          Lit (Word64 (n2w 34))],
                                                      Lit (Word64 (n2w 32))]],
                                              Lit (Word64 (n2w 32))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [Lit (Word64 (n2w 1095216660480)),
                                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Add (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (FromTo IntT (WordT W64))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Lit (Word64 (n2w 32))],
                                                                  Lit (Word64 (n2w 18446744022169944064))],
                                                              Lit (Word64 (n2w 42))],
                                                          Lit (Word64 (n2w 32))]],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [Lit (Word64 (n2w 1095216660480)),
                                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                [App (ast.Arith ast.Add (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (FromTo IntT (WordT W64))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v2")))],
                                                                          Lit (Word64 (n2w 32))],
                                                                      Lit (Word64 (n2w 18446744022169944064))],
                                                                  Lit (Word64 (n2w 50))],
                                                              Lit (Word64 (n2w 32))]],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 0))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 10)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 0)),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (Word8 (n2w 0)),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])]]]])))

/- HOL4: arm7Prog_env_22 = write «arm7_enc_jumpcmp_equal_reg» arm7_enc_jumpcmp_equal_reg_v arm7Prog_env_21 -/
def arm7Prog_env_22 : sem_env v :=
  write (implode (lit "arm7_enc_jumpcmp_equal_reg")) arm7_enc_jumpcmp_equal_reg_v arm7Prog_env_21

/- HOL4: arm7_enc_jump_v =
  Closure (merge_env arm7Prog_env_22 (merge_env ag32Prog_env_72 init_env)) «v1»
    (If
       (Log Andalso
          (App Opapp
             [App Opapp [Var (Short «word_le»); Lit (Word64 0xFE00000000000000w)];
              App (Arith Add (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                 Lit (Word64 0xFFFFFFF800000000w)]])
          (Log Andalso
             (App Opapp
                [App Opapp
                   [Var (Short «word_le»);
                    App (Arith Add (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                       Lit (Word64 0xFFFFFFF800000000w)]]; Lit (Word64 0x1FFFFFC00000000w)])
             (App (Test Equal (WordT W64))
                [App (Arith Add (WordT W64))
                   [App (Arith (Shift Lsl) (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                    Lit (Word64 0xFFFFFFF800000000w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64))
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4);
                          App (Arith (Div RoundDown) IntT)
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 32w)]]; Lit (IntLit 4)]]];
                    Lit (Word64 32w)]])))
       (Con (SOME (Short «::»))
          [App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                   [App (Arith (Shift Lsr) (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0xFF00000000w);
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith Add (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                   Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 34w)]; Lit (Word64 32w)]];
                       Lit (Word64 32w)]]]; Lit (Word8 0w)];
           Con (SOME (Short «::»))
             [App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0xFF00000000w);
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                      Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 42w)]; Lit (Word64 32w)]];
                          Lit (Word64 32w)]]]; Lit (Word8 0w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFF00000000w);
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v1»)]; Lit (Word64 32w)];
                                         Lit (Word64 0xFFFFFFF800000000w)]; Lit (Word64 50w)]; Lit (Word64 32w)]];
                             Lit (Word64 32w)]]]; Lit (Word8 0w)];
                 Con (SOME (Short «::»)) [Lit (Word8 234w); Con (SOME (Short «[]»)) []]]]])
       (Con (SOME (Short «::»))
          [Lit (Word8 0w);
           Con (SOME (Short «::»))
             [Lit (Word8 0w);
              Con (SOME (Short «::»))
                [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])) -/
def arm7_enc_jump_v : v :=
  Closure (merge_env arm7Prog_env_22 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (If
      (Log Andalso
        (App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 18302628885633695744))],
            App (ast.Arith ast.Add (WordT W64))
              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word64 (n2w 32))],
                Lit (Word64 (n2w 18446744039349813248))]])
        (Log Andalso
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_le"))),
                  App (ast.Arith ast.Add (WordT W64))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                          Lit (Word64 (n2w 32))],
                      Lit (Word64 (n2w 18446744039349813248))]],
              Lit (Word64 (n2w 144115170895986688))])
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith ast.Add (WordT W64))
                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))],
                      Lit (Word64 (n2w 32))],
                  Lit (Word64 (n2w 18446744039349813248))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64))
                    [App (ast.Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 4)),
                          App (ast.Arith (ast.Div RoundDown) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744039349813248))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (IntLit (int_of_num 4))]]],
                  Lit (Word64 (n2w 32))]])))
      (Con (some («namespace».Short (implode (lit "::"))))
        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 1095216660480)),
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Add (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 18446744039349813248))],
                                      Lit (Word64 (n2w 34))],
                                  Lit (Word64 (n2w 32))]],
                          Lit (Word64 (n2w 32))]]],
              Lit (Word8 (n2w 0))],
          Con (some («namespace».Short (implode (lit "::"))))
            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 1095216660480)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.Add (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v1")))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 18446744039349813248))],
                                          Lit (Word64 (n2w 42))],
                                      Lit (Word64 (n2w 32))]],
                              Lit (Word64 (n2w 32))]]],
                  Lit (Word8 (n2w 0))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                    [App (FromTo IntT (WordT W8))
                        [App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 1095216660480)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.Add (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v1")))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 18446744039349813248))],
                                              Lit (Word64 (n2w 50))],
                                          Lit (Word64 (n2w 32))]],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 234)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
      (Con (some («namespace».Short (implode (lit "::"))))
        [Lit (Word8 (n2w 0)),
          Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 0)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: arm7Prog_env_23 = write «arm7_enc_jump» arm7_enc_jump_v arm7Prog_env_22 -/
def arm7Prog_env_23 : sem_env v := write (implode (lit "arm7_enc_jump")) arm7_enc_jump_v arm7Prog_env_22

/- HOL4: arm7_enc_jumpreg_v =
  Closure (merge_env arm7Prog_env_23 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Con (SOME (Short «::»))
       [App (Arith Or (WordT W8))
          [App (Arith (Shift Lsr) (WordT W8))
             [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)];
              Lit (Word8 4w)]; Lit (Word8 16w)];
        Con (SOME (Short «::»))
          [Lit (Word8 255w);
           Con (SOME (Short «::»))
             [Lit (Word8 47w); Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]]) -/
def arm7_enc_jumpreg_v : v :=
  Closure (merge_env arm7Prog_env_23 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [App (ast.Arith ast.Or (WordT W8))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))], Lit (Word8 (n2w 4))],
                Lit (Word8 (n2w 4))],
            Lit (Word8 (n2w 16))],
        Con (some («namespace».Short (implode (lit "::"))))
          [Lit (Word8 (n2w 255)),
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 47)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])

/- HOL4: arm7Prog_env_24 = write «arm7_enc_jumpreg» arm7_enc_jumpreg_v arm7Prog_env_23 -/
def arm7Prog_env_24 : sem_env v := write (implode (lit "arm7_enc_jumpreg")) arm7_enc_jumpreg_v arm7Prog_env_23

/- HOL4: arm7_enc_mem_store_v =
  Closure (merge_env arm7Prog_env_24 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 128w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4294967295);
                                            App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                                  Lit (Word64 32w)]]]]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                          Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm7_enc_mem_store_v : v :=
  Closure (merge_env arm7Prog_env_24 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 128))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (ast.Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 4294967295)),
                                                App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v3")))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 32))]]]],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm7Prog_env_25 = write «arm7_enc_mem_store» arm7_enc_mem_store_v arm7Prog_env_24 -/
def arm7Prog_env_25 : sem_env v :=
  write (implode (lit "arm7_enc_mem_store")) arm7_enc_mem_store_v arm7Prog_env_24

/- HOL4: arm7_enc_mem_store8_v =
  Closure (merge_env arm7Prog_env_25 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 192w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4294967295);
                                            App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                                  Lit (Word64 32w)]]]]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 64w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm7_enc_mem_store8_v : v :=
  Closure (merge_env arm7Prog_env_25 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 192))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (ast.Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 4294967295)),
                                                App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v3")))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 32))]]]],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 64))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm7Prog_env_26 = write «arm7_enc_mem_store8» arm7_enc_mem_store8_v arm7Prog_env_25 -/
def arm7Prog_env_26 : sem_env v :=
  write (implode (lit "arm7_enc_mem_store8")) arm7_enc_mem_store8_v arm7Prog_env_25

/- HOL4: arm7_enc_mem_store16_v =
  Closure (merge_env arm7Prog_env_26 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 255)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                   Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 176w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 36w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 192w)]; Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 255)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (Arith Mul IntT)
                                              [Lit (IntLit 4294967295);
                                               App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                        Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)]];
                                   Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 176w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 36w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 64w)]; Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm7_enc_mem_store16_v : v :=
  Closure (merge_env arm7Prog_env_26 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 255))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 64424509440)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v3")))],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 32))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 176))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 36))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 192))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 255))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 64424509440)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [Lit (IntLit (int_of_num 4294967295)),
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 32))]]]],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 32))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 176))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 36))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 64))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm7Prog_env_27 = write «arm7_enc_mem_store16» arm7_enc_mem_store16_v arm7Prog_env_26 -/
def arm7Prog_env_27 : sem_env v :=
  write (implode (lit "arm7_enc_mem_store16")) arm7_enc_mem_store16_v arm7Prog_env_26

/- HOL4: arm7_enc_mem_store32_v =
  Closure (merge_env arm7Prog_env_27 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 128w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4294967295);
                                            App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                                  Lit (Word64 32w)]]]]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                          Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm7_enc_mem_store32_v : v :=
  Closure (merge_env arm7Prog_env_27 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 128))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (ast.Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 4294967295)),
                                                App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v3")))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 32))]]]],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 4))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm7Prog_env_28 = write «arm7_enc_mem_store32» arm7_enc_mem_store32_v arm7Prog_env_27 -/
def arm7Prog_env_28 : sem_env v :=
  write (implode (lit "arm7_enc_mem_store32")) arm7_enc_mem_store32_v arm7Prog_env_27

/- HOL4: arm7_enc_mem_load_v =
  Closure (merge_env arm7Prog_env_28 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 144w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4294967295);
                                            App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                                  Lit (Word64 32w)]]]]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 16w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm7_enc_mem_load_v : v :=
  Closure (merge_env arm7Prog_env_28 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 144))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (ast.Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 4294967295)),
                                                App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v3")))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 32))]]]],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 16))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm7Prog_env_29 = write «arm7_enc_mem_load» arm7_enc_mem_load_v arm7Prog_env_28 -/
def arm7Prog_env_29 : sem_env v :=
  write (implode (lit "arm7_enc_mem_load")) arm7_enc_mem_load_v arm7Prog_env_28

/- HOL4: arm7_enc_mem_load8_v =
  Closure (merge_env arm7Prog_env_29 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 208w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (If
                   (App (Test (Compare Leq) IntT)
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                       Lit (IntLit 255)])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 208w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                                  Lit (Word64 36w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                                Lit (Word8 0w)];
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                Lit (Word8 4w)]];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                Lit (Word8 208w)];
                             Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]])
                   (Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4294967295);
                                            App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                                  Lit (Word64 32w)]]]]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 80w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (If
                   (App (Test (Compare Leq) IntT)
                      [App (Arith (Mod RoundDown) IntT)
                         [App (Arith Mul IntT)
                            [Lit (IntLit 4294967295);
                             App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                   Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 255)])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (Arith Mul IntT)
                                                 [Lit (IntLit 4294967295);
                                                  App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith (Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                           Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 208w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0xF00000000w);
                                            App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                       [App (Arith Mul IntT)
                                                          [Lit (IntLit 4294967295);
                                                           App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith (Shift Lsl) (WordT W64))
                                                                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                    Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                     Lit (Word64 32w)]; Lit (Word64 36w)]; Lit (Word64 32w)]];
                                         Lit (Word64 32w)]]]; Lit (Word8 0w)];
                             App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                Lit (Word8 4w)]];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                                Lit (Word8 80w)];
                             Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]])
                   (Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w);
                          Con (SOME (Short «::»))
                            [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])))))) -/
def arm7_enc_mem_load8_v : v :=
  Closure (merge_env arm7Prog_env_29 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 208))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (If
              (App (ast.Test (Compare Leq) IntT)
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 32))]],
                  Lit (IntLit (int_of_num 255))])
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 64424509440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v3")))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Lit (Word8 (n2w 208))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 64424509440)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v3")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 36))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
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
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 208))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (ast.Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 4294967295)),
                                                App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v3")))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 32))]]]],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 80))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (If
              (App (ast.Test (Compare Leq) IntT)
                [App (ast.Arith (ast.Mod RoundDown) IntT)
                    [App (ast.Arith ast.Mul IntT)
                        [Lit (IntLit (int_of_num 4294967295)),
                          App (FromTo (WordT W64) IntT)
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 32))]]],
                      Lit (IntLit (int_of_num 4294967296))],
                  Lit (IntLit (int_of_num 255))])
              (Con (some («namespace».Short (implode (lit "::"))))
                [App (ast.Arith ast.Or (WordT W8))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 64424509440)),
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [App (ast.Arith ast.Mul IntT)
                                                    [Lit (IntLit (int_of_num 4294967295)),
                                                      App (FromTo (WordT W64) IntT)
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v3")))],
                                                                  Lit (Word64 (n2w 32))],
                                                              Lit (Word64 (n2w 32))]]]],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Lit (Word8 (n2w 208))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [Lit (Word64 (n2w 64424509440)),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [App (ast.Arith ast.Mul IntT)
                                                                [Lit (IntLit (int_of_num 4294967295)),
                                                                  App (FromTo (WordT W64) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v3")))],
                                                                              Lit (Word64 (n2w 32))],
                                                                          Lit (Word64 (n2w 32))]]]],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 36))],
                                                  Lit (Word64 (n2w 32))]],
                                          Lit (Word64 (n2w 32))]]],
                              Lit (Word8 (n2w 0))],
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
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                      Lit (Word8 (n2w 4))],
                                  Lit (Word8 (n2w 4))],
                              Lit (Word8 (n2w 80))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 0)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))))

/- HOL4: arm7Prog_env_30 = write «arm7_enc_mem_load8» arm7_enc_mem_load8_v arm7Prog_env_29 -/
def arm7Prog_env_30 : sem_env v :=
  write (implode (lit "arm7_enc_mem_load8")) arm7_enc_mem_load8_v arm7Prog_env_29

/- HOL4: arm7_enc_mem_load16_v =
  Closure (merge_env arm7Prog_env_30 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 255)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                   Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 176w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 36w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 208w)]; Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 255)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xF00000000w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (Arith Mul IntT)
                                              [Lit (IntLit 4294967295);
                                               App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                        Lit (Word64 32w)]; Lit (Word64 32w)]]]]; Lit (Word64 32w)]];
                                   Lit (Word64 32w)]]]; Lit (Word8 0w)]; Lit (Word8 176w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 36w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 80w)]; Con (SOME (Short «::»)) [Lit (Word8 225w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm7_enc_mem_load16_v : v :=
  Closure (merge_env arm7Prog_env_30 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 255))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 64424509440)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v3")))],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 32))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 176))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 36))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 208))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 255))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Or (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 64424509440)),
                                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (ast.Arith ast.Mul IntT)
                                                  [Lit (IntLit (int_of_num 4294967295)),
                                                    App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                                Lit (Word64 (n2w 32))],
                                                            Lit (Word64 (n2w 32))]]]],
                                            Lit (Word64 (n2w 32))]],
                                    Lit (Word64 (n2w 32))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 176))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 36))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 80))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 225)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm7Prog_env_31 = write «arm7_enc_mem_load16» arm7_enc_mem_load16_v arm7Prog_env_30 -/
def arm7Prog_env_31 : sem_env v :=
  write (implode (lit "arm7_enc_mem_load16")) arm7_enc_mem_load16_v arm7Prog_env_30

/- HOL4: arm7_enc_mem_load32_v =
  Closure (merge_env arm7Prog_env_31 (merge_env ag32Prog_env_72 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If
             (App Opapp
                [App Opapp [Var (Short «word_le»); Lit (Word64 0w)];
                 App (Arith (Shift Lsl) (WordT W64))
                   [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]])
             (If
                (App (Test (Compare Leq) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]; Lit (Word64 32w)]];
                    Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)]];
                                Lit (Word64 32w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                               Lit (Word64 40w)]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                             Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 144w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))
             (If
                (App (Test (Compare Leq) IntT)
                   [App (Arith (Mod RoundDown) IntT)
                      [App (Arith Mul IntT)
                         [Lit (IntLit 4294967295);
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]; Lit (IntLit 4294967296)]; Lit (IntLit 4095)])
                (Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64))
                                        [App (Arith Mul IntT)
                                           [Lit (IntLit 4294967295);
                                            App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 32w)];
                                                  Lit (Word64 32w)]]]]; Lit (Word64 32w)]]; Lit (Word64 32w)]]];
                       Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0xF00000000w);
                                         App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (Arith Mul IntT)
                                                       [Lit (IntLit 4294967295);
                                                        App (FromTo (WordT W64) IntT)
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith (Shift Lsl) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 32w)]; Lit (Word64 32w)]]]];
                                                  Lit (Word64 32w)]; Lit (Word64 40w)]; Lit (Word64 32w)]];
                                      Lit (Word64 32w)]]]; Lit (Word8 0w)];
                          App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v1»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 4w)]];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v2»)]; Lit (Word8 4w)]; Lit (Word8 4w)];
                             Lit (Word8 16w)]; Con (SOME (Short «::»)) [Lit (Word8 229w); Con (SOME (Short «[]»)) []]]]])
                (Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 0w);
                       Con (SOME (Short «::»))
                         [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]]))))) -/
def arm7_enc_mem_load32_v : v :=
  Closure (merge_env arm7Prog_env_31 (merge_env ag32Prog_env_72 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (If
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le"))), Lit (Word64 (n2w 0))],
              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                  Lit (Word64 (n2w 32))]])
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (FromTo (WordT W64) IntT)
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 32))]],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 144))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [App (ast.Arith (ast.Mod RoundDown) IntT)
                  [App (ast.Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 4294967295)),
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]],
                    Lit (IntLit (int_of_num 4294967296))],
                Lit (IntLit (int_of_num 4095))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 1095216660480)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (ast.Arith ast.Mul IntT)
                                              [Lit (IntLit (int_of_num 4294967295)),
                                                App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v3")))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 32))]]]],
                                        Lit (Word64 (n2w 32))]],
                                Lit (Word64 (n2w 32))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [Lit (Word64 (n2w 64424509440)),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (ast.Arith ast.Mul IntT)
                                                              [Lit (IntLit (int_of_num 4294967295)),
                                                                App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 32))],
                                                                        Lit (Word64 (n2w 32))]]]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 40))],
                                                Lit (Word64 (n2w 32))]],
                                        Lit (Word64 (n2w 32))]]],
                            Lit (Word8 (n2w 0))],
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
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word8 (n2w 4))],
                                Lit (Word8 (n2w 4))],
                            Lit (Word8 (n2w 16))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 229)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 0)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])))))

/- HOL4: arm7Prog_env_32 = write «arm7_enc_mem_load32» arm7_enc_mem_load32_v arm7Prog_env_31 -/
def arm7Prog_env_32 : sem_env v :=
  write (implode (lit "arm7_enc_mem_load32")) arm7_enc_mem_load32_v arm7Prog_env_31

end arm7Prog
