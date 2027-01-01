import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.Arm7Prog
import CakeML.Compiler.Bootstrap.Translation.Arm8Prog
import CakeML.Compiler.Encoders.Arm8.Arm8Target
import CakeML.Compiler.Encoders.Asm.Asm
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.CvTranslator.CvNested
import CakeML.L3MachineCode.Arm8.Model.Arm8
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
import CakeML.Compiler.Bootstrap.Translation.Generated.Arm7Prog8
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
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

/- HOL4: word_le_1_v =
  Closure (merge_env empty_env (merge_env arm7Prog_env_79 init_env)) «v1»
    (Fun «v2»
       (App (Test (Compare Leq) IntT)
          [Let (SOME «x») (App (FromTo (WordT W64) IntT) [Var (Short «v1»)])
             (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 9223372036854775808)]) (Var (Short «x»))
                (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 18446744073709551616)]));
           Let (SOME «x») (App (FromTo (WordT W64) IntT) [Var (Short «v2»)])
             (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 9223372036854775808)]) (Var (Short «x»))
                (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 18446744073709551616)]))])) -/
def word_le_1_v : v :=
  Closure (merge_env empty_env (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App (ast.Test (Compare Leq) IntT)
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

/- HOL4: arm8Prog_env = write «word_le_1» word_le_1_v empty_env -/
def arm8Prog_env : sem_env v := write (implode (lit "word_le_1")) word_le_1_v empty_env

/- HOL4: ct_curr_v =
  Recclosure (merge_env arm8Prog_env (merge_env arm7Prog_env_79 init_env))
    [(«ct_curr»,«v1»,
      Fun «v2»
        (If
           (Log Orelse
              (App (Test Equal BoolT)
                 [App (Arith Not BoolT)
                    [App (Test Equal (WordT W64))
                       [App (Arith And (WordT W64)) [Lit (Word64 1w); Var (Short «v2»)]; Lit (Word64 0w)]];
                  Var (Short «v1»)])
              (If (Var (Short «v1»)) (App (Test Equal (WordT W64)) [Var (Short «v2»); Lit (Word64 0w)])
                 (App (Test Equal (WordT W64)) [Var (Short «v2»); Lit (Word64 0xFFFFFFFFFFFFFFFFw)]))) (Lit (IntLit 0))
           (App (Arith Add IntT)
              [Lit (IntLit 1);
               App Opapp
                 [App Opapp [Var (Short «ct_curr»); Var (Short «v1»)];
                  App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 1w)]]])))] «ct_curr» -/
def ct_curr_v : v :=
  Recclosure (merge_env arm8Prog_env (merge_env arm7Prog_env_79 init_env))
    [(implode (lit "ct_curr"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (If
            (Log Orelse
              (App (ast.Test ast.Equal BoolT)
                [App (ast.Arith ast.Not BoolT)
                    [App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 1)), Ident («namespace».Short (implode (lit "v2")))],
                          Lit (Word64 (n2w 0))]],
                  Ident («namespace».Short (implode (lit "v1")))])
              (If (Ident («namespace».Short (implode (lit "v1"))))
                (App (ast.Test ast.Equal (WordT W64))
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 0))])
                (App (ast.Test ast.Equal (WordT W64))
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 18446744073709551615))])))
            (Lit (IntLit (int_of_num 0)))
            (App (ast.Arith ast.Add IntT)
              [Lit (IntLit (int_of_num 1)),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ct_curr"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 1))]]])))]
    (implode (lit "ct_curr"))

/- HOL4: arm8Prog_env_0 = write «ct_curr» ct_curr_v arm8Prog_env -/
def arm8Prog_env_0 : sem_env v := write (implode (lit "ct_curr")) ct_curr_v arm8Prog_env

/- HOL4: any_word64_ror_v =
  Recclosure (merge_env arm8Prog_env_0 (merge_env arm7Prog_env_79 init_env))
    [(«any_word64_ror»,«v2»,
      Fun «v1»
        (If (App (Test (Compare Leq) IntT) [Lit (IntLit 64); Var (Short «v1»)])
           (App Opapp
              [App Opapp [Var (Short «any_word64_ror»); Var (Short «v2»)];
               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 64)])
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))])
           (If (App (Test (Compare Leq) IntT) [Lit (IntLit 32); Var (Short «v1»)])
              (App Opapp
                 [App Opapp
                    [Var (Short «any_word64_ror»);
                     App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 32w)]];
                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 32)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»)))])
              (If (App (Test (Compare Leq) IntT) [Lit (IntLit 16); Var (Short «v1»)])
                 (App Opapp
                    [App Opapp
                       [Var (Short «any_word64_ror»);
                        App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 16w)]];
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 16)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))])
                 (If (App (Test (Compare Leq) IntT) [Lit (IntLit 8); Var (Short «v1»)])
                    (App Opapp
                       [App Opapp
                          [Var (Short «any_word64_ror»);
                           App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 8w)]];
                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 8)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»)))])
                    (If (App (Test (Compare Leq) IntT) [Lit (IntLit 4); Var (Short «v1»)])
                       (App Opapp
                          [App Opapp
                             [Var (Short «any_word64_ror»);
                              App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 4w)]];
                           Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 4)])
                             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Var (Short «k»)))])
                       (If (App (Test (Compare Leq) IntT) [Lit (IntLit 2); Var (Short «v1»)])
                          (App Opapp
                             [App Opapp
                                [Var (Short «any_word64_ror»);
                                 App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 2w)]];
                              Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 2)])
                                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                   (Var (Short «k»)))])
                          (If (App (Test (Compare Leq) IntT) [Lit (IntLit 1); Var (Short «v1»)])
                             (App (Arith (Shift Ror) (WordT W64)) [Var (Short «v2»); Lit (Word64 1w)])
                             (Var (Short «v2»))))))))))] «any_word64_ror» -/
def any_word64_ror_v : v :=
  Recclosure (merge_env arm8Prog_env_0 (merge_env arm7Prog_env_79 init_env))
    [(implode (lit "any_word64_ror"), implode (lit "v2"),
        Fun (implode (lit "v1"))
          (If
            (App (ast.Test (Compare Leq) IntT)
              [Lit (IntLit (int_of_num 64)), Ident («namespace».Short (implode (lit "v1")))])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Let (some (implode (lit "k")))
                  (App (ast.Arith ast.Sub IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 64))])
                  (If
                    (App (ast.Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
            (If
              (App (ast.Test (Compare Leq) IntT)
                [Lit (IntLit (int_of_num 32)), Ident («namespace».Short (implode (lit "v1")))])
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                      App (ast.Arith (ast.Shift Ror) (WordT W64))
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 32))]],
                  Let (some (implode (lit "k")))
                    (App (ast.Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 32))])
                    (If
                      (App (ast.Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
              (If
                (App (ast.Test (Compare Leq) IntT)
                  [Lit (IntLit (int_of_num 16)), Ident («namespace».Short (implode (lit "v1")))])
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                        App (ast.Arith (ast.Shift Ror) (WordT W64))
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 16))]],
                    Let (some (implode (lit "k")))
                      (App (ast.Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                      (If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                (If
                  (App (ast.Test (Compare Leq) IntT)
                    [Lit (IntLit (int_of_num 8)), Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                          App (ast.Arith (ast.Shift Ror) (WordT W64))
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 8))]],
                      Let (some (implode (lit "k")))
                        (App (ast.Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8))])
                        (If
                          (App (ast.Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                  (If
                    (App (ast.Test (Compare Leq) IntT)
                      [Lit (IntLit (int_of_num 4)), Ident («namespace».Short (implode (lit "v1")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                            App (ast.Arith (ast.Shift Ror) (WordT W64))
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 4))]],
                        Let (some (implode (lit "k")))
                          (App (ast.Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))])
                          (If
                            (App (ast.Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                    (If
                      (App (ast.Test (Compare Leq) IntT)
                        [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                              App (ast.Arith (ast.Shift Ror) (WordT W64))
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 2))]],
                          Let (some (implode (lit "k")))
                            (App (ast.Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))])
                            (If
                              (App (ast.Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
                      (If
                        (App (ast.Test (Compare Leq) IntT)
                          [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v1")))])
                        (App (ast.Arith (ast.Shift Ror) (WordT W64))
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 1))])
                        (Ident («namespace».Short (implode (lit "v2"))))))))))))]
    (implode (lit "any_word64_ror"))

/- HOL4: arm8Prog_env_1 = write «any_word64_ror» any_word64_ror_v arm8Prog_env_0 -/
def arm8Prog_env_1 : sem_env v := write (implode (lit "any_word64_ror")) any_word64_ror_v arm8Prog_env_0

/- HOL4: encodebitmaskaux_v =
  Closure (merge_env arm8Prog_env_1 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Let (SOME «v6»)
       (App Opapp
          [App Opapp [Var (Short «ct_curr»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
           Var (Short «v7»)])
       (If (App (Test Equal IntT) [Var (Short «v6»); Lit (IntLit 0)])
          (Let (SOME «v3»)
             (App Opapp
                [App Opapp [Var (Short «ct_curr»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                 Var (Short «v7»)])
             (Let (SOME «v2»)
                (App Opapp
                   [App Opapp [Var (Short «ct_curr»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                    App Opapp [App Opapp [Var (Short «any_word64_ror»); Var (Short «v7»)]; Var (Short «v3»)]])
                (Let (SOME «v1»)
                   (App Opapp
                      [App Opapp [Var (Short «ct_curr»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                       App Opapp
                         [App Opapp [Var (Short «any_word64_ror»); Var (Short «v7»)];
                          App (Arith Add IntT) [Var (Short «v3»); Var (Short «v2»)]]])
                   (Con NONE
                      [App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)];
                       Con NONE
                         [Var (Short «v1»);
                          Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v3»)])
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (Var (Short «k»)))]]))))
          (Let (SOME «v5»)
             (App Opapp
                [App Opapp [Var (Short «ct_curr»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                 App Opapp [App Opapp [Var (Short «any_word64_ror»); Var (Short «v7»)]; Var (Short «v6»)]])
             (Let (SOME «v4»)
                (App Opapp
                   [App Opapp [Var (Short «ct_curr»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                    App Opapp
                      [App Opapp [Var (Short «any_word64_ror»); Var (Short «v7»)];
                       App (Arith Add IntT) [Var (Short «v6»); Var (Short «v5»)]]])
                (Con NONE
                   [App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)];
                    Con NONE
                      [Var (Short «v5»);
                       Let (SOME «k»)
                         (App (Arith Sub IntT)
                            [App (Arith Add IntT) [Var (Short «v4»); Var (Short «v5»)]; Var (Short «v6»)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)))]]))))) -/
def encodebitmaskaux_v : v :=
  Closure (merge_env arm8Prog_env_1 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Let (some (implode (lit "v6")))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "ct_curr"))),
              App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
          Ident («namespace».Short (implode (lit "v7")))])
      (If (App (ast.Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 0))])
        (Let (some (implode (lit "v3")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "ct_curr"))),
                  App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
              Ident («namespace».Short (implode (lit "v7")))])
          (Let (some (implode (lit "v2")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ct_curr"))),
                    App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                        Ident («namespace».Short (implode (lit "v7")))],
                    Ident («namespace».Short (implode (lit "v3")))]])
            (Let (some (implode (lit "v1")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ct_curr"))),
                      App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      App (ast.Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))]]])
              (Con none
                [App (ast.Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Let (some (implode (lit "k")))
                        (App (ast.Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Ident («namespace».Short (implode (lit "v3")))])
                        (If
                          (App (ast.Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]]))))
        (Let (some (implode (lit "v5")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "ct_curr"))),
                  App (ast.Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Ident («namespace».Short (implode (lit "v6")))]])
          (Let (some (implode (lit "v4")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ct_curr"))),
                    App (ast.Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "any_word64_ror"))),
                        Ident («namespace».Short (implode (lit "v7")))],
                    App (ast.Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v6"))),
                        Ident («namespace».Short (implode (lit "v5")))]]])
            (Con none
              [App (ast.Arith ast.Add IntT)
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v5")))],
                Con none
                  [Ident («namespace».Short (implode (lit "v5"))),
                    Let (some (implode (lit "k")))
                      (App (ast.Arith ast.Sub IntT)
                        [App (ast.Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v6")))])
                      (If
                        (App (ast.Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]])))))

/- HOL4: arm8Prog_env_2 = write «encodebitmaskaux» encodebitmaskaux_v arm8Prog_env_1 -/
def arm8Prog_env_2 : sem_env v := write (implode (lit "encodebitmaskaux")) encodebitmaskaux_v arm8Prog_env_1

/- HOL4: w2v_v =
  Closure (merge_env arm8Prog_env_2 (merge_env arm7Prog_env_79 init_env)) «v1»
    (Con (SOME (Short «::»))
       [App (Arith Not BoolT)
          [App (Test Equal (WordT W8)) [App (Arith And (WordT W8)) [Lit (Word8 128w); Var (Short «v1»)]; Lit (Word8 0w)]];
        Con (SOME (Short «::»))
          [App (Arith Not BoolT)
             [App (Test Equal (WordT W8))
                [App (Arith And (WordT W8)) [Lit (Word8 64w); Var (Short «v1»)]; Lit (Word8 0w)]];
           Con (SOME (Short «::»))
             [App (Arith Not BoolT)
                [App (Test Equal (WordT W8))
                   [App (Arith And (WordT W8)) [Lit (Word8 32w); Var (Short «v1»)]; Lit (Word8 0w)]];
              Con (SOME (Short «::»))
                [App (Arith Not BoolT)
                   [App (Test Equal (WordT W8))
                      [App (Arith And (WordT W8)) [Lit (Word8 16w); Var (Short «v1»)]; Lit (Word8 0w)]];
                 Con (SOME (Short «::»))
                   [App (Arith Not BoolT)
                      [App (Test Equal (WordT W8))
                         [App (Arith And (WordT W8)) [Lit (Word8 8w); Var (Short «v1»)]; Lit (Word8 0w)]];
                    Con (SOME (Short «::»))
                      [App (Arith Not BoolT)
                         [App (Test Equal (WordT W8))
                            [App (Arith And (WordT W8)) [Lit (Word8 4w); Var (Short «v1»)]; Lit (Word8 0w)]];
                       Con (SOME (Short «[]»)) []]]]]]]) -/
def w2v_v : v :=
  Closure (merge_env arm8Prog_env_2 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Short (implode (lit "::"))))
      [App (ast.Arith ast.Not BoolT)
          [App (ast.Test ast.Equal (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [Lit (Word8 (n2w 128)), Ident («namespace».Short (implode (lit "v1")))],
                Lit (Word8 (n2w 0))]],
        Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Not BoolT)
              [App (ast.Test ast.Equal (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [Lit (Word8 (n2w 64)), Ident («namespace».Short (implode (lit "v1")))],
                    Lit (Word8 (n2w 0))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [App (ast.Arith ast.Not BoolT)
                  [App (ast.Test ast.Equal (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [Lit (Word8 (n2w 32)), Ident («namespace».Short (implode (lit "v1")))],
                        Lit (Word8 (n2w 0))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Not BoolT)
                      [App (ast.Test ast.Equal (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [Lit (Word8 (n2w 16)), Ident («namespace».Short (implode (lit "v1")))],
                            Lit (Word8 (n2w 0))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Not BoolT)
                          [App (ast.Test ast.Equal (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [Lit (Word8 (n2w 8)), Ident («namespace».Short (implode (lit "v1")))],
                                Lit (Word8 (n2w 0))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Not BoolT)
                              [App (ast.Test ast.Equal (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Lit (Word8 (n2w 4)), Ident («namespace».Short (implode (lit "v1")))],
                                    Lit (Word8 (n2w 0))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])

/- HOL4: arm8Prog_env_3 = write «w2v» w2v_v arm8Prog_env_2 -/
def arm8Prog_env_3 : sem_env v := write (implode (lit "w2v")) w2v_v arm8Prog_env_2

/- HOL4: log2_v =
  Recclosure (merge_env arm8Prog_env_3 (merge_env arm7Prog_env_79 init_env))
    [(«log2»,«v1»,
      If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 2)]) (Lit (IntLit 0))
        (App (Arith Add IntT)
           [App Opapp [Var (Short «log2»); App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]];
            Lit (IntLit 1)]))] «log2» -/
def log2_v : v :=
  Recclosure (merge_env arm8Prog_env_3 (merge_env arm7Prog_env_79 init_env))
    [(implode (lit "log2"), implode (lit "v1"),
        If
          (App (ast.Test (Compare Lt) IntT)
            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))])
          (Lit (IntLit (int_of_num 0)))
          (App (ast.Arith ast.Add IntT)
            [App Opapp
                [Ident («namespace».Short (implode (lit "log2"))),
                  App (ast.Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]],
              Lit (IntLit (int_of_num 1))]))]
    (implode (lit "log2"))

/- HOL4: arm8Prog_env_4 = write «log2» log2_v arm8Prog_env_3 -/
def arm8Prog_env_4 : sem_env v := write (implode (lit "log2")) log2_v arm8Prog_env_3

/- HOL4: replicate_v =
  Closure (merge_env arm8Prog_env_4 (merge_env arm7Prog_env_79 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [Var (Long «List» (Short «concat»));
           App Opapp
             [App Opapp [Var (Long «List» (Short «genlist»)); App Opapp [Var (Short «const»); Var (Short «v2»)]];
              Var (Short «v1»)]])) -/
def replicate_v : v :=
  Closure (merge_env arm8Prog_env_4 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "concat")))),
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "const"))),
                      Ident («namespace».Short (implode (lit "v2")))]],
              Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: arm8Prog_env_5 = write «replicate» replicate_v arm8Prog_env_4 -/
def arm8Prog_env_5 : sem_env v := write (implode (lit "replicate")) replicate_v arm8Prog_env_4

/- HOL4: rotate_v =
  Closure (merge_env arm8Prog_env_5 (merge_env arm7Prog_env_79 init_env)) «v4»
    (Fun «v3»
       (Let (SOME «v2») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)])
          (Let (SOME «v1») (App (Arith (Mod RoundDown) IntT) [Var (Short «v3»); Var (Short «v2»)])
             (If
                (Log Orelse (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
                   (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])) (Var (Short «v4»))
                (App ListAppend
                   [App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «field»);
                             Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»)))]; Lit (IntLit 0)]; Var (Short «v4»)];
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «field»);
                             Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»)))]; Var (Short «v1»)]; Var (Short «v4»)]]))))) -/
def rotate_v : v :=
  Closure (merge_env arm8Prog_env_5 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Let (some (implode (lit "v2")))
        (App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
            Ident («namespace».Short (implode (lit "v4")))])
        (Let (some (implode (lit "v1")))
          (App (ast.Arith (ast.Mod RoundDown) IntT)
            [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
          (If
            (Log Orelse
              (App (ast.Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
              (App (ast.Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))]))
            (Ident («namespace».Short (implode (lit "v4"))))
            (App ListAppend
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "field"))),
                            Let (some (implode (lit "k")))
                              (App (ast.Arith ast.Sub IntT)
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                              (If
                                (App (ast.Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                        Lit (IntLit (int_of_num 0))],
                    Ident («namespace».Short (implode (lit "v4")))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "field"))),
                            Let (some (implode (lit "k")))
                              (App (ast.Arith ast.Sub IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                              (If
                                (App (ast.Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v4")))]])))))

/- HOL4: arm8Prog_env_6 = write «rotate» rotate_v arm8Prog_env_5 -/
def arm8Prog_env_6 : sem_env v := write (implode (lit "rotate")) rotate_v arm8Prog_env_5

/- HOL4: decodebitmasks_v =
  Closure (merge_env arm8Prog_env_6 (merge_env arm7Prog_env_79 init_env)) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon NONE [Pvar «v16»; Pvar «v15»],
         Mat (Var (Short «v15»))
           [(Pcon NONE [Pvar «v14»; Pvar «v13»],
             Mat (Var (Short «v13»))
               [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                 Let (SOME «v6»)
                   (If
                      (App (Test Equal (WordT W8))
                         [Let (SOME «v8_%%genvar%%1525_»)
                            (App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8)) [Var (Short «v16»); Lit (Word8 128w)]; Lit (Word8 6w)])
                            (Let (SOME «v7_%%genvar%%1526_»)
                               (App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith Xor (WordT W8)) [Lit (Word8 252w); Var (Short «v14»)];
                                      Lit (Word8 252w)]; Lit (Word8 1w)])
                               (App (Arith Or (WordT W8))
                                  [Var (Short «v7_%%genvar%%1526_»);
                                   App (Arith (Shift Lsl) (WordT W8)) [Var (Short «v8_%%genvar%%1525_»); Lit (Word8 6w)]]));
                          Lit (Word8 0w)]) (Lit (IntLit (-1)))
                      (Let (SOME «x»)
                         (App (FromTo (WordT W8) IntT)
                            [App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App Opapp
                                        [Var (Short «log2»);
                                         App (FromTo (WordT W8) IntT)
                                           [App (Arith (Shift Lsr) (WordT W8))
                                              [App (Arith (Shift Lsr) (WordT W8))
                                                 [App (Arith And (WordT W8))
                                                    [Let (SOME «v10_%%genvar%%1527_»)
                                                       (App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Var (Short «v16»); Lit (Word8 128w)]; Lit (Word8 6w)])
                                                       (Let (SOME «v9_%%genvar%%1528_»)
                                                          (App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [App (Arith Xor (WordT W8))
                                                                   [Lit (Word8 252w); Var (Short «v14»)];
                                                                 Lit (Word8 252w)]; Lit (Word8 1w)])
                                                          (App (Arith Or (WordT W8))
                                                             [Var (Short «v9_%%genvar%%1528_»);
                                                              App (Arith (Shift Lsl) (WordT W8))
                                                                [Var (Short «v10_%%genvar%%1527_»); Lit (Word8 6w)]]));
                                                     Lit (Word8 254w)]; Lit (Word8 0w)]; Lit (Word8 1w)]]]];
                                   Lit (Word8 1w)]; Lit (Word8 1w)]])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «x»); Lit (IntLit 64)]) (Var (Short «x»))
                            (App (Arith Sub IntT) [Var (Short «x»); Lit (IntLit 128)]))))
                   (If (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 1)]) (Con (SOME (Short «None»)) [])
                      (Let (SOME «v5»)
                         (Let (SOME «k») (Var (Short «v6»))
                            (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                               (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»))))
                         (Let (SOME «v4»)
                            (App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [Let (SOME «k»)
                                     (App (Arith Sub IntT)
                                        [App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v5»)];
                                         Lit (IntLit 1)])
                                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                        (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 2w)])
                            (Let (SOME «v3») (App (Arith And (WordT W8)) [Var (Short «v14»); Var (Short «v4»)])
                               (Let (SOME «v2») (App (Arith And (WordT W8)) [Var (Short «v12»); Var (Short «v4»)])
                                  (If
                                     (Log Andalso (Var (Short «v11»))
                                        (App (Test Equal (WordT W8)) [Var (Short «v3»); Var (Short «v4»)]))
                                     (Con (SOME (Short «None»)) [])
                                     (Let (SOME «v1»)
                                        (App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Var (Short «v5»)])
                                        (Con (SOME (Short «Some»))
                                           [Con NONE
                                              [App (FromTo IntT (WordT W64))
                                                 [App Opapp
                                                    [Var (Short «v2n»);
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Short «replicate»);
                                                           App Opapp
                                                             [App Opapp
                                                                [Var (Short «rotate»);
                                                                 App Opapp
                                                                   [App Opapp
                                                                      [App Opapp
                                                                         [Var (Long «List» (Short «pad_left»));
                                                                          App (Test (Compare Lt) IntT)
                                                                            [Lit (IntLit 0); Lit (IntLit 0)]];
                                                                       Var (Short «v1»)];
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [App Opapp
                                                                            [Var (Long «List» (Short «pad_left»));
                                                                             App (Test (Compare Leq) IntT)
                                                                               [Lit (IntLit 0); Lit (IntLit 0)]];
                                                                          App (Arith Add IntT)
                                                                            [App (FromTo (WordT W8) IntT)
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [Var (Short «v3»); Lit (Word8 2w)]];
                                                                             Lit (IntLit 1)]];
                                                                       Con (SOME (Short «[]»)) []]]];
                                                              App (FromTo (WordT W8) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W8))
                                                                   [Var (Short «v2»); Lit (Word8 2w)]]]];
                                                        App (Arith (Div RoundDown) IntT)
                                                          [Lit (IntLit 64);
                                                           If
                                                             (App (Test (Compare Lt) IntT)
                                                                [App (Arith Add IntT)
                                                                   [App (FromTo (WordT W8) IntT)
                                                                      [App (Arith (Shift Lsr) (WordT W8))
                                                                         [Var (Short «v3»); Lit (Word8 2w)]];
                                                                    Lit (IntLit 1)]; Var (Short «v1»)])
                                                             (Var (Short «v1»))
                                                             (App (Arith Add IntT)
                                                                [App (FromTo (WordT W8) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W8))
                                                                      [Var (Short «v3»); Lit (Word8 2w)]];
                                                                 Lit (IntLit 1)])]]]];
                                               App (FromTo IntT (WordT W64))
                                                 [App Opapp
                                                    [Var (Short «v2n»);
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Short «replicate»);
                                                           App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Long «List» (Short «pad_left»));
                                                                    App (Test (Compare Lt) IntT)
                                                                      [Lit (IntLit 0); Lit (IntLit 0)]];
                                                                 Var (Short «v1»)];
                                                              App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Long «List» (Short «pad_left»));
                                                                       App (Test (Compare Leq) IntT)
                                                                         [Lit (IntLit 0); Lit (IntLit 0)]];
                                                                    App (Arith Add IntT)
                                                                      [App Opapp
                                                                         [Var (Short «v2n»);
                                                                          App Opapp
                                                                            [App Opapp
                                                                               [App Opapp
                                                                                  [Var (Short «field»);
                                                                                   Let (SOME «k»)
                                                                                     (App (Arith Sub IntT)
                                                                                        [Var (Short «v5»);
                                                                                         Lit (IntLit 1)])
                                                                                     (If
                                                                                        (App (Test (Compare Lt) IntT)
                                                                                           [Var (Short «k»);
                                                                                            Lit (IntLit 0)])
                                                                                        (Lit (IntLit 0))
                                                                                        (Var (Short «k»)))];
                                                                                Lit (IntLit 0)];
                                                                             App Opapp
                                                                               [Var (Short «w2v»);
                                                                                App (Arith Add (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [App (Arith Mul IntT)
                                                                                           [Lit (IntLit 63);
                                                                                            App (FromTo (WordT W8) IntT)
                                                                                              [App
                                                                                                 (Arith (Shift Lsr)
                                                                                                    (WordT W8))
                                                                                                 [Var (Short «v2»);
                                                                                                  Lit (Word8 2w)]]]];
                                                                                      Lit (Word8 2w)]; Var (Short «v3»)]]]];
                                                                       Lit (IntLit 1)]]; Con (SOME (Short «[]»)) []]]];
                                                        App (Arith (Div RoundDown) IntT)
                                                          [Lit (IntLit 64);
                                                           If
                                                             (App (Test (Compare Lt) IntT)
                                                                [App (Arith Add IntT)
                                                                   [App Opapp
                                                                      [Var (Short «v2n»);
                                                                       App Opapp
                                                                         [App Opapp
                                                                            [App Opapp
                                                                               [Var (Short «field»);
                                                                                Let (SOME «k»)
                                                                                  (App (Arith Sub IntT)
                                                                                     [Var (Short «v5»); Lit (IntLit 1)])
                                                                                  (If
                                                                                     (App (Test (Compare Lt) IntT)
                                                                                        [Var (Short «k»);
                                                                                         Lit (IntLit 0)])
                                                                                     (Lit (IntLit 0)) (Var (Short «k»)))];
                                                                             Lit (IntLit 0)];
                                                                          App Opapp
                                                                            [Var (Short «w2v»);
                                                                             App (Arith Add (WordT W8))
                                                                               [App (Arith (Shift Lsl) (WordT W8))
                                                                                  [App (FromTo IntT (WordT W8))
                                                                                     [App (Arith Mul IntT)
                                                                                        [Lit (IntLit 63);
                                                                                         App (FromTo (WordT W8) IntT)
                                                                                           [App
                                                                                              (Arith (Shift Lsr)
                                                                                                 (WordT W8))
                                                                                              [Var (Short «v2»);
                                                                                               Lit (Word8 2w)]]]];
                                                                                   Lit (Word8 2w)]; Var (Short «v3»)]]]];
                                                                    Lit (IntLit 1)]; Var (Short «v1»)])
                                                             (Var (Short «v1»))
                                                             (App (Arith Add IntT)
                                                                [App Opapp
                                                                   [Var (Short «v2n»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [App Opapp
                                                                            [Var (Short «field»);
                                                                             Let (SOME «k»)
                                                                               (App (Arith Sub IntT)
                                                                                  [Var (Short «v5»); Lit (IntLit 1)])
                                                                               (If
                                                                                  (App (Test (Compare Lt) IntT)
                                                                                     [Var (Short «k»); Lit (IntLit 0)])
                                                                                  (Lit (IntLit 0)) (Var (Short «k»)))];
                                                                          Lit (IntLit 0)];
                                                                       App Opapp
                                                                         [Var (Short «w2v»);
                                                                          App (Arith Add (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (FromTo IntT (WordT W8))
                                                                                  [App (Arith Mul IntT)
                                                                                     [Lit (IntLit 63);
                                                                                      App (FromTo (WordT W8) IntT)
                                                                                        [App
                                                                                           (Arith (Shift Lsr) (WordT W8))
                                                                                           [Var (Short «v2»);
                                                                                            Lit (Word8 2w)]]]];
                                                                                Lit (Word8 2w)]; Var (Short «v3»)]]]];
                                                                 Lit (IntLit 1)])]]]]]])))))))))])])]) -/
def decodebitmasks_v : v :=
  Closure (merge_env arm8Prog_env_6 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Mat (Ident («namespace».Short (implode (lit "v15"))))
            [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                Mat (Ident («namespace».Short (implode (lit "v13"))))
                  [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Let (some (implode (lit "v6")))
                        (If
                          (App (ast.Test ast.Equal (WordT W8))
                            [Let (some (implode (lit "v8_%%genvar%%1525_")))
                                (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith ast.And (WordT W8))
                                      [Ident («namespace».Short (implode (lit "v16"))), Lit (Word8 (n2w 128))],
                                    Lit (Word8 (n2w 6))])
                                (Let (some (implode (lit "v7_%%genvar%%1526_")))
                                  (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                    [App (ast.Arith ast.And (WordT W8))
                                        [App (ast.Arith ast.Xor (WordT W8))
                                            [Lit (Word8 (n2w 252)), Ident («namespace».Short (implode (lit "v14")))],
                                          Lit (Word8 (n2w 252))],
                                      Lit (Word8 (n2w 1))])
                                  (App (ast.Arith ast.Or (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v7_%%genvar%%1526_"))),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [Ident («namespace».Short (implode (lit "v8_%%genvar%%1525_"))),
                                          Lit (Word8 (n2w 6))]])),
                              Lit (Word8 (n2w 0))])
                          (Lit (IntLit (-int_of_num 1)))
                          (Let (some (implode (lit "x")))
                            (App (FromTo (WordT W8) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "log2"))),
                                                App (FromTo (WordT W8) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [Let (some (implode (lit "v10_%%genvar%%1527_")))
                                                                  (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                    [App (ast.Arith ast.And (WordT W8))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v16"))),
                                                                          Lit (Word8 (n2w 128))],
                                                                      Lit (Word8 (n2w 6))])
                                                                  (Let (some (implode (lit "v9_%%genvar%%1528_")))
                                                                    (App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [App (ast.Arith ast.Xor (WordT W8))
                                                                              [Lit (Word8 (n2w 252)),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v14")))],
                                                                            Lit (Word8 (n2w 252))],
                                                                        Lit (Word8 (n2w 1))])
                                                                    (App (ast.Arith ast.Or (WordT W8))
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v9_%%genvar%%1528_"))),
                                                                        App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10_%%genvar%%1527_"))),
                                                                            Lit (Word8 (n2w 6))]])),
                                                                Lit (Word8 (n2w 254))],
                                                            Lit (Word8 (n2w 0))],
                                                        Lit (Word8 (n2w 1))]]]],
                                        Lit (Word8 (n2w 1))],
                                    Lit (Word8 (n2w 1))]])
                            (If
                              (App (ast.Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 64))])
                              (Ident («namespace».Short (implode (lit "x"))))
                              (App (ast.Arith ast.Sub IntT)
                                [Ident («namespace».Short (implode (lit "x"))), Lit (IntLit (int_of_num 128))]))))
                        (If
                          (App (ast.Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))])
                          (Con (some («namespace».Short (implode (lit "None")))) [])
                          (Let (some (implode (lit "v5")))
                            (Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v6"))))
                              (If
                                (App (ast.Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (App (ast.Arith ast.Sub IntT)
                                  [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                                (Ident («namespace».Short (implode (lit "k"))))))
                            (Let (some (implode (lit "v4")))
                              (App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [Let (some (implode (lit "k")))
                                        (App (ast.Arith ast.Sub IntT)
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "exp"))),
                                                    Lit (IntLit (int_of_num 2))],
                                                Ident («namespace».Short (implode (lit "v5")))],
                                            Lit (IntLit (int_of_num 1))])
                                        (If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Lit (Word8 (n2w 2))])
                              (Let (some (implode (lit "v3")))
                                (App (ast.Arith ast.And (WordT W8))
                                  [Ident («namespace».Short (implode (lit "v14"))),
                                    Ident («namespace».Short (implode (lit "v4")))])
                                (Let (some (implode (lit "v2")))
                                  (App (ast.Arith ast.And (WordT W8))
                                    [Ident («namespace».Short (implode (lit "v12"))),
                                      Ident («namespace».Short (implode (lit "v4")))])
                                  (If
                                    (Log Andalso (Ident («namespace».Short (implode (lit "v11"))))
                                      (App (ast.Test ast.Equal (WordT W8))
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          Ident («namespace».Short (implode (lit "v4")))]))
                                    (Con (some («namespace».Short (implode (lit "None")))) [])
                                    (Let (some (implode (lit "v1")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "exp"))),
                                              Lit (IntLit (int_of_num 2))],
                                          Ident («namespace».Short (implode (lit "v5")))])
                                      (Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [App (FromTo IntT (WordT W64))
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "v2n"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "replicate"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "rotate"))),
                                                                      App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "List"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "pad_left")))),
                                                                                  App (ast.Test (Compare Lt) IntT)
                                                                                    [Lit (IntLit (int_of_num 0)),
                                                                                      Lit (IntLit (int_of_num 0))]],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v1")))],
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [Ident
                                                                                        («namespace».Long
                                                                                          (implode (lit "List"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "pad_left")))),
                                                                                      App (ast.Test (Compare Leq) IntT)
                                                                                        [Lit (IntLit (int_of_num 0)),
                                                                                          Lit (IntLit (int_of_num 0))]],
                                                                                  App (ast.Arith ast.Add IntT)
                                                                                    [App (FromTo (WordT W8) IntT)
                                                                                        [App
                                                                                            (ast.Arith (ast.Shift Lsr)
                                                                                              (WordT W8))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v3"))),
                                                                                              Lit (Word8 (n2w 2))]],
                                                                                      Lit (IntLit (int_of_num 1))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "[]"))))
                                                                                []]]],
                                                                  App (FromTo (WordT W8) IntT)
                                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                                          Lit (Word8 (n2w 2))]]]],
                                                          App (ast.Arith (ast.Div RoundDown) IntT)
                                                            [Lit (IntLit (int_of_num 64)),
                                                              If
                                                                (App (ast.Test (Compare Lt) IntT)
                                                                  [App (ast.Arith ast.Add IntT)
                                                                      [App (FromTo (WordT W8) IntT)
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3"))),
                                                                                Lit (Word8 (n2w 2))]],
                                                                        Lit (IntLit (int_of_num 1))],
                                                                    Ident («namespace».Short (implode (lit "v1")))])
                                                                (Ident («namespace».Short (implode (lit "v1"))))
                                                                (App (ast.Arith ast.Add IntT)
                                                                  [App (FromTo (WordT W8) IntT)
                                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3"))),
                                                                            Lit (Word8 (n2w 2))]],
                                                                    Lit (IntLit (int_of_num 1))])]]]],
                                              App (FromTo IntT (WordT W64))
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "v2n"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "replicate"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "pad_left")))),
                                                                          App (ast.Test (Compare Lt) IntT)
                                                                            [Lit (IntLit (int_of_num 0)),
                                                                              Lit (IntLit (int_of_num 0))]],
                                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "pad_left")))),
                                                                              App (ast.Test (Compare Leq) IntT)
                                                                                [Lit (IntLit (int_of_num 0)),
                                                                                  Lit (IntLit (int_of_num 0))]],
                                                                          App (ast.Arith ast.Add IntT)
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v2n"))),
                                                                                  App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "field"))),
                                                                                              Let
                                                                                                (some
                                                                                                  (implode (lit "k")))
                                                                                                (App
                                                                                                  (ast.Arith ast.Sub
                                                                                                    IntT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v5"))),
                                                                                                    Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          1))])
                                                                                                (If
                                                                                                  (App
                                                                                                    (ast.Test
                                                                                                      (Compare Lt) IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit "k"))),
                                                                                                      Lit
                                                                                                        (IntLit
                                                                                                          (int_of_num
                                                                                                            0))])
                                                                                                  (Lit
                                                                                                    (IntLit
                                                                                                      (int_of_num 0)))
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "k")))))],
                                                                                          Lit (IntLit (int_of_num 0))],
                                                                                      App Opapp
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "w2v"))),
                                                                                          App
                                                                                            (ast.Arith ast.Add
                                                                                              (WordT W8))
                                                                                            [App
                                                                                                (ast.Arith
                                                                                                  (ast.Shift Lsl)
                                                                                                  (WordT W8))
                                                                                                [App
                                                                                                    (FromTo IntT
                                                                                                      (WordT W8))
                                                                                                    [App
                                                                                                        (ast.Arith
                                                                                                          ast.Mul IntT)
                                                                                                        [Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                63)),
                                                                                                          App
                                                                                                            (FromTo
                                                                                                              (WordT W8)
                                                                                                              IntT)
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
                                                                                                                          "v2"))),
                                                                                                                  Lit
                                                                                                                    (Word8
                                                                                                                      (n2w
                                                                                                                        2))]]]],
                                                                                                  Lit (Word8 (n2w 2))],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v3")))]]]],
                                                                              Lit (IntLit (int_of_num 1))]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          App (ast.Arith (ast.Div RoundDown) IntT)
                                                            [Lit (IntLit (int_of_num 64)),
                                                              If
                                                                (App (ast.Test (Compare Lt) IntT)
                                                                  [App (ast.Arith ast.Add IntT)
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v2n"))),
                                                                            App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "field"))),
                                                                                        Let (some (implode (lit "k")))
                                                                                          (App (ast.Arith ast.Sub IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v5"))),
                                                                                              Lit
                                                                                                (IntLit
                                                                                                  (int_of_num 1))])
                                                                                          (If
                                                                                            (App
                                                                                              (ast.Test (Compare Lt)
                                                                                                IntT)
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "k"))),
                                                                                                Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 0))])
                                                                                            (Lit
                                                                                              (IntLit (int_of_num 0)))
                                                                                            (Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k")))))],
                                                                                    Lit (IntLit (int_of_num 0))],
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "w2v"))),
                                                                                    App (ast.Arith ast.Add (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [App
                                                                                                  (ast.Arith ast.Mul
                                                                                                    IntT)
                                                                                                  [Lit
                                                                                                      (IntLit
                                                                                                        (int_of_num
                                                                                                          63)),
                                                                                                    App
                                                                                                      (FromTo (WordT W8)
                                                                                                        IntT)
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
                                                                                                            (WordT W8))
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v2"))),
                                                                                                            Lit
                                                                                                              (Word8
                                                                                                                (n2w
                                                                                                                  2))]]]],
                                                                                            Lit (Word8 (n2w 2))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v3")))]]]],
                                                                        Lit (IntLit (int_of_num 1))],
                                                                    Ident («namespace».Short (implode (lit "v1")))])
                                                                (Ident («namespace».Short (implode (lit "v1"))))
                                                                (App (ast.Arith ast.Add IntT)
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "v2n"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "field"))),
                                                                                    Let (some (implode (lit "k")))
                                                                                      (App (ast.Arith ast.Sub IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v5"))),
                                                                                          Lit (IntLit (int_of_num 1))])
                                                                                      (If
                                                                                        (App
                                                                                          (ast.Test (Compare Lt) IntT)
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "k"))),
                                                                                            Lit
                                                                                              (IntLit (int_of_num 0))])
                                                                                        (Lit (IntLit (int_of_num 0)))
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "k")))))],
                                                                                Lit (IntLit (int_of_num 0))],
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "w2v"))),
                                                                                App (ast.Arith ast.Add (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [App (ast.Arith ast.Mul IntT)
                                                                                              [Lit
                                                                                                  (IntLit
                                                                                                    (int_of_num 63)),
                                                                                                App
                                                                                                  (FromTo (WordT W8)
                                                                                                    IntT)
                                                                                                  [App
                                                                                                      (ast.Arith
                                                                                                        (ast.Shift Lsr)
                                                                                                        (WordT W8))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v2"))),
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w
                                                                                                              2))]]]],
                                                                                        Lit (Word8 (n2w 2))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))]]]],
                                                                    Lit (IntLit (int_of_num 1))])]]]]]])))))))))])])])

/- HOL4: arm8Prog_env_7 = write «decodebitmasks» decodebitmasks_v arm8Prog_env_6 -/
def arm8Prog_env_7 : sem_env v := write (implode (lit "decodebitmasks")) decodebitmasks_v arm8Prog_env_6

/- HOL4: encodebitmask_v =
  Closure (merge_env arm8Prog_env_7 (merge_env arm7Prog_env_79 init_env)) «v14»
    (Let (SOME «v13») (App Opapp [Var (Short «encodebitmaskaux»); Var (Short «v14»)])
       (Mat (Var (Short «v13»))
          [(Pcon NONE [Pvar «v12»; Pvar «v11»],
            Mat (Var (Short «v11»))
              [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                Let (SOME «v8»)
                  (If (App (Test Equal IntT) [Var (Short «v12»); Lit (IntLit 64)])
                     (Con NONE
                        [Lit (Word8 128w);
                         Con NONE
                           [App (Arith (Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                 [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v10»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 2w)];
                            App (Arith (Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Var (Short «v9»)]; Lit (Word8 2w)]]])
                     (Con NONE
                        [Lit (Word8 0w);
                         Con NONE
                           [App (Arith Or (WordT W8))
                              [App (Arith Xor (WordT W8))
                                 [Lit (Word8 252w);
                                  App (Arith (Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                       [Let (SOME «k»)
                                          (App (Arith Sub IntT)
                                             [App (Arith Mul IntT) [Var (Short «v12»); Lit (IntLit 2)]; Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 2w)]];
                               App (Arith (Shift Lsl) (WordT W8))
                                 [App (FromTo IntT (WordT W8))
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v10»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]; Lit (Word8 2w)]];
                            App (Arith (Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Var (Short «v9»)]; Lit (Word8 2w)]]]))
                  (Mat (Var (Short «v8»))
                     [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                       Mat (Var (Short «v6»))
                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                           Mat
                             (App Opapp
                                [Var (Short «decodebitmasks»);
                                 Con NONE
                                   [Var (Short «v7»);
                                    Con NONE
                                      [Var (Short «v5»);
                                       Con NONE
                                         [Var (Short «v4»);
                                          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]])
                             [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                              (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                               Mat (Var (Short «v3»))
                                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                   If (App (Test Equal (WordT W64)) [Var (Short «v14»); Var (Short «v2»)])
                                     (Con (SOME (Short «Some»))
                                        [Con NONE [Var (Short «v7»); Con NONE [Var (Short «v5»); Var (Short «v4»)]]])
                                     (Con (SOME (Short «None»)) []))])])])]))])])) -/
def encodebitmask_v : v :=
  Closure (merge_env arm8Prog_env_7 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v14"))
    (Let (some (implode (lit "v13")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "encodebitmaskaux"))), Ident («namespace».Short (implode (lit "v14")))])
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
            Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Let (some (implode (lit "v8")))
                    (If
                      (App (ast.Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 64))])
                      (Con none
                        [Lit (Word8 (n2w 128)),
                          Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [Let (some (implode (lit "k")))
                                        (App (ast.Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Lit (IntLit (int_of_num 1))])
                                        (If
                                          (App (ast.Test (Compare Lt) IntT)
                                            [Ident («namespace».Short (implode (lit "k"))),
                                              Lit (IntLit (int_of_num 0))])
                                          (Lit (IntLit (int_of_num 0)))
                                          (Ident («namespace».Short (implode (lit "k")))))],
                                  Lit (Word8 (n2w 2))],
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word8 (n2w 2))]]])
                      (Con none
                        [Lit (Word8 (n2w 0)),
                          Con none
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith ast.Xor (WordT W8))
                                    [Lit (Word8 (n2w 252)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [Let (some (implode (lit "k")))
                                                (App (ast.Arith ast.Sub IntT)
                                                  [App (ast.Arith ast.Mul IntT)
                                                      [Ident («namespace».Short (implode (lit "v12"))),
                                                        Lit (IntLit (int_of_num 2))],
                                                    Lit (IntLit (int_of_num 1))])
                                                (If
                                                  (App (ast.Test (Compare Lt) IntT)
                                                    [Ident («namespace».Short (implode (lit "k"))),
                                                      Lit (IntLit (int_of_num 0))])
                                                  (Lit (IntLit (int_of_num 0)))
                                                  (Ident («namespace».Short (implode (lit "k")))))],
                                          Lit (Word8 (n2w 2))]],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [Let (some (implode (lit "k")))
                                            (App (ast.Arith ast.Sub IntT)
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Lit (IntLit (int_of_num 1))])
                                            (If
                                              (App (ast.Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))],
                                      Lit (Word8 (n2w 2))]],
                              App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v9")))],
                                  Lit (Word8 (n2w 2))]]]))
                    (Mat (Ident («namespace».Short (implode (lit "v8"))))
                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                          Mat (Ident («namespace».Short (implode (lit "v6"))))
                            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "decodebitmasks"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  App (ast.Test (Compare Leq) IntT)
                                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                            If
                                              (App (ast.Test ast.Equal (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v14"))),
                                                  Ident («namespace».Short (implode (lit "v2")))])
                                              (Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [Ident («namespace».Short (implode (lit "v7"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v5"))),
                                                          Ident («namespace».Short (implode (lit "v4")))]]])
                                              (Con (some («namespace».Short (implode (lit "None")))) []))])])])]))])]))

/- HOL4: arm8Prog_env_8 = write «encodebitmask» encodebitmask_v arm8Prog_env_7 -/
def arm8Prog_env_8 : sem_env v := write (implode (lit "encodebitmask")) encodebitmask_v arm8Prog_env_7

/- HOL4: arm8_enc_const_v =
  Closure (merge_env arm8Prog_env_8 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v6»
       (If
          (App (Test Equal (WordT W64))
             [App (Arith And (WordT W64))
                [Lit (Word64 0xFFFFFFFFFFFF0000w); App (FromTo IntT (WordT W64)) [Var (Short «v6»)]]; Lit (Word64 0w)])
          (Con (SOME (Short «::»))
             [App (Arith Or (WordT W8))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 7w)]; Lit (Word64 0w)]]];
                       Lit (Word8 0w)]; Lit (Word8 5w)];
                 App (Arith (Shift Lsr) (WordT W8))
                   [App (Arith And (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                    Lit (Word8 3w)]];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 3w)];
                                Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                 Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 11w)];
                                      Lit (Word64 31w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 128w)];
                    Con (SOME (Short «::»)) [Lit (Word8 210w); Con (SOME (Short «[]»)) []]]]])
          (If
             (App (Test Equal (WordT W64))
                [App (Arith And (WordT W64))
                   [Lit (Word64 0xFFFFFFFF0000FFFFw); App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                 Lit (Word64 0w)])
             (Con (SOME (Short «::»))
                [App (Arith Or (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 16w)];
                                      Lit (Word64 7w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 5w)];
                    App (Arith (Shift Lsr) (WordT W8))
                      [App (Arith And (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                       Lit (Word8 3w)]];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 19w)];
                                   Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 27w)];
                                         Lit (Word64 31w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 160w)];
                       Con (SOME (Short «::»)) [Lit (Word8 210w); Con (SOME (Short «[]»)) []]]]])
             (If
                (App (Test Equal (WordT W64))
                   [App (Arith And (WordT W64))
                      [Lit (Word64 0xFFFF0000FFFFFFFFw); App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                    Lit (Word64 0w)])
                (Con (SOME (Short «::»))
                   [App (Arith Or (WordT W8))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 7w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 5w)];
                       App (Arith (Shift Lsr) (WordT W8))
                         [App (Arith And (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                          Lit (Word8 3w)]];
                    Con (SOME (Short «::»))
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 35w)];
                                      Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 43w)];
                                            Lit (Word64 31w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 192w)];
                          Con (SOME (Short «::»)) [Lit (Word8 210w); Con (SOME (Short «[]»)) []]]]])
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith And (WordT W64))
                         [Lit (Word64 0xFFFFFFFFFFFFw); App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                       Lit (Word64 0w)])
                   (Con (SOME (Short «::»))
                      [App (Arith Or (WordT W8))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 48w)];
                                            Lit (Word64 7w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 5w)];
                          App (Arith (Shift Lsr) (WordT W8))
                            [App (Arith And (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)]; Lit (Word8 248w)];
                             Lit (Word8 3w)]];
                       Con (SOME (Short «::»))
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                               [App (FromTo (WordT W64) IntT)
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 51w)];
                                         Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                          Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 59w)];
                                               Lit (Word64 31w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 224w)];
                             Con (SOME (Short «::»)) [Lit (Word8 210w); Con (SOME (Short «[]»)) []]]]])
                   (If
                      (App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0xFFFFFFFFFFFF0000w);
                             App (Arith Xor (WordT W64))
                               [Lit (Word64 0xFFFFFFFFFFFFFFFFw); App (FromTo IntT (WordT W64)) [Var (Short «v6»)]]];
                          Lit (Word64 0w)])
                      (Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith Xor (WordT W64))
                                                 [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                  App (FromTo IntT (WordT W64)) [Var (Short «v6»)]]; Lit (Word64 7w)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 5w)];
                             App (Arith (Shift Lsr) (WordT W8))
                               [App (Arith And (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                   Lit (Word8 248w)]; Lit (Word8 3w)]];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Xor (WordT W64))
                                                 [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                  App (FromTo IntT (WordT W64)) [Var (Short «v6»)]]; Lit (Word64 3w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Xor (WordT W64))
                                                       [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                        App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                     Lit (Word64 11w)]; Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)]; Lit (Word8 128w)];
                                Con (SOME (Short «::»)) [Lit (Word8 146w); Con (SOME (Short «[]»)) []]]]])
                      (If
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFFFFFFFF0000FFFFw);
                                App (Arith Xor (WordT W64))
                                  [Lit (Word64 0xFFFFFFFFFFFFFFFFw); App (FromTo IntT (WordT W64)) [Var (Short «v6»)]]];
                             Lit (Word64 0w)])
                         (Con (SOME (Short «::»))
                            [App (Arith Or (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Xor (WordT W64))
                                                       [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                        App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                     Lit (Word64 16w)]; Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)]; Lit (Word8 5w)];
                                App (Arith (Shift Lsr) (WordT W8))
                                  [App (Arith And (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                      Lit (Word8 248w)]; Lit (Word8 3w)]];
                             Con (SOME (Short «::»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith Xor (WordT W64))
                                                    [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                     App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                  Lit (Word64 19w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                   Lit (Word8 0w)];
                                Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Xor (WordT W64))
                                                          [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                           App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                        Lit (Word64 27w)]; Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 160w)];
                                   Con (SOME (Short «::»)) [Lit (Word8 146w); Con (SOME (Short «[]»)) []]]]])
                         (If
                            (App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFFFF0000FFFFFFFFw);
                                   App (Arith Xor (WordT W64))
                                     [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                      App (FromTo IntT (WordT W64)) [Var (Short «v6»)]]]; Lit (Word64 0w)])
                            (Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Xor (WordT W64))
                                                          [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                           App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                        Lit (Word64 32w)]; Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)]; Lit (Word8 5w)];
                                   App (Arith (Shift Lsr) (WordT W8))
                                     [App (Arith And (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                         Lit (Word8 248w)]; Lit (Word8 3w)]];
                                Con (SOME (Short «::»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith Xor (WordT W64))
                                                       [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                        App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                     Lit (Word64 35w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                      Lit (Word8 0w)];
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Xor (WordT W64))
                                                             [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                              App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                           Lit (Word64 43w)]; Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 192w)];
                                      Con (SOME (Short «::»)) [Lit (Word8 146w); Con (SOME (Short «[]»)) []]]]])
                            (If
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0xFFFFFFFFFFFFw);
                                      App (Arith Xor (WordT W64))
                                        [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                         App (FromTo IntT (WordT W64)) [Var (Short «v6»)]]]; Lit (Word64 0w)])
                               (Con (SOME (Short «::»))
                                  [App (Arith Or (WordT W8))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith Xor (WordT W64))
                                                             [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                              App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                           Lit (Word64 48w)]; Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)]; Lit (Word8 5w)];
                                      App (Arith (Shift Lsr) (WordT W8))
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]; Lit (Word8 3w)]];
                                   Con (SOME (Short «::»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                           [App (FromTo (WordT W64) IntT)
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith And (WordT W64))
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith Xor (WordT W64))
                                                          [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                           App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                        Lit (Word64 51w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                         Lit (Word8 0w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith Or (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (Arith Xor (WordT W64))
                                                                [Lit (Word64 0xFFFFFFFFFFFFFFFFw);
                                                                 App (FromTo IntT (WordT W64)) [Var (Short «v6»)]];
                                                              Lit (Word64 59w)]; Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Lit (Word8 224w)];
                                         Con (SOME (Short «::»)) [Lit (Word8 146w); Con (SOME (Short «[]»)) []]]]])
                               (Mat
                                  (App Opapp
                                     [Var (Short «encodebitmask»); App (FromTo IntT (WordT W64)) [Var (Short «v6»)]])
                                  [(Pcon (SOME (Short «None»)) [],
                                    Con (SOME (Short «::»))
                                      [App (Arith Or (WordT W8))
                                         [App (Arith (Shift Lsl) (WordT W8))
                                            [App (Arith (Shift Lsl) (WordT W8))
                                               [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                     [App (Arith (Shift Lsr) (WordT W64))
                                                        [App (Arith And (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                                            Lit (Word64 7w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                             Lit (Word8 5w)];
                                          App (Arith (Shift Lsr) (WordT W8))
                                            [App (Arith And (WordT W8))
                                               [App (Arith (Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                Lit (Word8 248w)]; Lit (Word8 3w)]];
                                       Con (SOME (Short «::»))
                                         [App (Arith (Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                               [App (FromTo (WordT W64) IntT)
                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                     [App (Arith And (WordT W64))
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                                            Lit (Word64 3w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                             Lit (Word8 0w)];
                                          Con (SOME (Short «::»))
                                            [App (Arith Or (WordT W8))
                                               [App (Arith (Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                     [App (FromTo (WordT W64) IntT)
                                                        [App (Arith (Shift Lsr) (WordT W64))
                                                           [App (Arith And (WordT W64))
                                                              [App (Arith (Shift Lsr) (WordT W64))
                                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                                                  Lit (Word64 11w)]; Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                                   Lit (Word8 0w)]; Lit (Word8 128w)];
                                             Con (SOME (Short «::»))
                                               [Lit (Word8 242w);
                                                Con (SOME (Short «::»))
                                                  [App (Arith Or (WordT W8))
                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                        [App (Arith (Shift Lsl) (WordT W8))
                                                           [App (FromTo IntT (WordT W8))
                                                              [App (FromTo (WordT W64) IntT)
                                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                                    [App (Arith And (WordT W64))
                                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                                          [App (FromTo IntT (WordT W64))
                                                                             [Var (Short «v6»)]; Lit (Word64 16w)];
                                                                        Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                                            Lit (Word8 0w)]; Lit (Word8 5w)];
                                                      App (Arith (Shift Lsr) (WordT W8))
                                                        [App (Arith And (WordT W8))
                                                           [App (Arith (Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8)) [Var (Short «v7»)];
                                                               Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)]];
                                                   Con (SOME (Short «::»))
                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                           [App (FromTo (WordT W64) IntT)
                                                              [App (Arith (Shift Lsr) (WordT W64))
                                                                 [App (Arith And (WordT W64))
                                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                                       [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                                                        Lit (Word64 19w)]; Lit (Word64 255w)];
                                                                  Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                      Con (SOME (Short «::»))
                                                        [App (Arith Or (WordT W8))
                                                           [App (Arith (Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                 [App (FromTo (WordT W64) IntT)
                                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                                       [App (Arith And (WordT W64))
                                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                                             [App (FromTo IntT (WordT W64))
                                                                                [Var (Short «v6»)]; Lit (Word64 27w)];
                                                                           Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                                               Lit (Word8 0w)]; Lit (Word8 160w)];
                                                         Con (SOME (Short «::»))
                                                           [Lit (Word8 242w);
                                                            Con (SOME (Short «::»))
                                                              [App (Arith Or (WordT W8))
                                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                                       [App (FromTo IntT (WordT W8))
                                                                          [App (FromTo (WordT W64) IntT)
                                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                                [App (Arith And (WordT W64))
                                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                                      [App (FromTo IntT (WordT W64))
                                                                                         [Var (Short «v6»)];
                                                                                       Lit (Word64 32w)];
                                                                                    Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                                                        Lit (Word8 0w)]; Lit (Word8 5w)];
                                                                  App (Arith (Shift Lsr) (WordT W8))
                                                                    [App (Arith And (WordT W8))
                                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                             [Var (Short «v7»)]; Lit (Word8 3w)];
                                                                        Lit (Word8 248w)]; Lit (Word8 3w)]];
                                                               Con (SOME (Short «::»))
                                                                 [App (Arith (Shift Lsl) (WordT W8))
                                                                    [App (FromTo IntT (WordT W8))
                                                                       [App (FromTo (WordT W64) IntT)
                                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                                             [App (Arith And (WordT W64))
                                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                                   [App (FromTo IntT (WordT W64))
                                                                                      [Var (Short «v6»)];
                                                                                    Lit (Word64 35w)];
                                                                                 Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                                                     Lit (Word8 0w)];
                                                                  Con (SOME (Short «::»))
                                                                    [App (Arith Or (WordT W8))
                                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                                          [App (FromTo IntT (WordT W8))
                                                                             [App (FromTo (WordT W64) IntT)
                                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                                   [App (Arith And (WordT W64))
                                                                                      [App
                                                                                         (Arith (Shift Lsr) (WordT W64))
                                                                                         [App (FromTo IntT (WordT W64))
                                                                                            [Var (Short «v6»)];
                                                                                          Lit (Word64 43w)];
                                                                                       Lit (Word64 31w)];
                                                                                    Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                                        Lit (Word8 192w)];
                                                                     Con (SOME (Short «::»))
                                                                       [Lit (Word8 242w);
                                                                        Con (SOME (Short «::»))
                                                                          [App (Arith Or (WordT W8))
                                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                                   [App (FromTo IntT (WordT W8))
                                                                                      [App (FromTo (WordT W64) IntT)
                                                                                         [App
                                                                                            (Arith (Shift Lsr)
                                                                                               (WordT W64))
                                                                                            [App (Arith And (WordT W64))
                                                                                               [App
                                                                                                  (Arith (Shift Lsr)
                                                                                                     (WordT W64))
                                                                                                  [App
                                                                                                     (FromTo IntT
                                                                                                        (WordT W64))
                                                                                                     [Var (Short «v6»)];
                                                                                                   Lit (Word64 48w)];
                                                                                                Lit (Word64 7w)];
                                                                                             Lit (Word64 0w)]]];
                                                                                    Lit (Word8 0w)]; Lit (Word8 5w)];
                                                                              App (Arith (Shift Lsr) (WordT W8))
                                                                                [App (Arith And (WordT W8))
                                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                         [Var (Short «v7»)];
                                                                                       Lit (Word8 3w)];
                                                                                    Lit (Word8 248w)]; Lit (Word8 3w)]];
                                                                           Con (SOME (Short «::»))
                                                                             [App (Arith (Shift Lsl) (WordT W8))
                                                                                [App (FromTo IntT (WordT W8))
                                                                                   [App (FromTo (WordT W64) IntT)
                                                                                      [App
                                                                                         (Arith (Shift Lsr) (WordT W64))
                                                                                         [App (Arith And (WordT W64))
                                                                                            [App
                                                                                               (Arith (Shift Lsr)
                                                                                                  (WordT W64))
                                                                                               [App
                                                                                                  (FromTo IntT
                                                                                                     (WordT W64))
                                                                                                  [Var (Short «v6»)];
                                                                                                Lit (Word64 51w)];
                                                                                             Lit (Word64 255w)];
                                                                                          Lit (Word64 0w)]]];
                                                                                 Lit (Word8 0w)];
                                                                              Con (SOME (Short «::»))
                                                                                [App (Arith Or (WordT W8))
                                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                         [App (FromTo (WordT W64) IntT)
                                                                                            [App
                                                                                               (Arith (Shift Lsr)
                                                                                                  (WordT W64))
                                                                                               [App
                                                                                                  (Arith And (WordT W64))
                                                                                                  [App
                                                                                                     (Arith (Shift Lsr)
                                                                                                        (WordT W64))
                                                                                                     [App
                                                                                                        (FromTo IntT
                                                                                                           (WordT W64))
                                                                                                        [Var
                                                                                                           (Short «v6»)];
                                                                                                      Lit (Word64 59w)];
                                                                                                   Lit (Word64 31w)];
                                                                                                Lit (Word64 0w)]]];
                                                                                       Lit (Word8 0w)];
                                                                                    Lit (Word8 224w)];
                                                                                 Con (SOME (Short «::»))
                                                                                   [Lit (Word8 242w);
                                                                                    Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                                    Mat (Var (Short «v5»))
                                      [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                        Mat (Var (Short «v3»))
                                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                            Con (SOME (Short «::»))
                                              [App (Arith Or (WordT W8))
                                                 [App (Arith (Shift Lsr) (WordT W8))
                                                    [App (Arith And (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8)) [Var (Short «v7»)];
                                                           Lit (Word8 3w)]; Lit (Word8 248w)]; Lit (Word8 3w)];
                                                  Lit (Word8 224w)];
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Var (Short «v2»); Lit (Word8 252w)]; Lit (Word8 2w)];
                                                        Lit (Word8 2w)]; Lit (Word8 3w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith Or (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (Arith (Shift Lsr) (WordT W8))
                                                             [App (Arith And (WordT W8))
                                                                [Var (Short «v4»); Lit (Word8 128w)]; Lit (Word8 7w)];
                                                           Lit (Word8 6w)];
                                                        App (Arith (Shift Lsr) (WordT W8))
                                                          [App (Arith And (WordT W8))
                                                             [Var (Short «v1»); Lit (Word8 252w)]; Lit (Word8 2w)]];
                                                     Con (SOME (Short «::»))
                                                       [Lit (Word8 178w); Con (SOME (Short «[]»)) []]]]])])])])))))))))) -/
def arm8_enc_const_v : v :=
  Closure (merge_env arm8Prog_env_8 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (If
        (App (ast.Test ast.Equal (WordT W64))
          [App (ast.Arith ast.And (WordT W64))
              [Lit (Word64 (n2w 18446744073709486080)),
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]],
            Lit (Word64 (n2w 0))])
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith ast.Or (WordT W8))
              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 7))],
                                    Lit (Word64 (n2w 0))]]],
                        Lit (Word8 (n2w 0))],
                    Lit (Word8 (n2w 5))],
                App (ast.Arith (ast.Shift Lsr) (WordT W8))
                  [App (ast.Arith ast.And (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 255))],
                                Lit (Word64 (n2w 0))]]],
                    Lit (Word8 (n2w 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v6")))],
                                                Lit (Word64 (n2w 11))],
                                            Lit (Word64 (n2w 31))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Lit (Word8 (n2w 128))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 210)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
        (If
          (App (ast.Test ast.Equal (WordT W64))
            [App (ast.Arith ast.And (WordT W64))
                [Lit (Word64 (n2w 18446744069414649855)),
                  App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]],
              Lit (Word64 (n2w 0))])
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
                                              Lit (Word64 (n2w 16))],
                                          Lit (Word64 (n2w 7))],
                                      Lit (Word64 (n2w 0))]]],
                          Lit (Word8 (n2w 0))],
                      Lit (Word8 (n2w 5))],
                  App (ast.Arith (ast.Shift Lsr) (WordT W8))
                    [App (ast.Arith ast.And (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 19))],
                                      Lit (Word64 (n2w 255))],
                                  Lit (Word64 (n2w 0))]]],
                      Lit (Word8 (n2w 0))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (FromTo IntT (WordT W64))
                                                    [Ident («namespace».Short (implode (lit "v6")))],
                                                  Lit (Word64 (n2w 27))],
                                              Lit (Word64 (n2w 31))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Lit (Word8 (n2w 160))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 210)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [App (ast.Arith ast.And (WordT W64))
                  [Lit (Word64 (n2w 18446462603027808255)),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]],
                Lit (Word64 (n2w 0))])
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
                                                  [Ident («namespace».Short (implode (lit "v6")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 7))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Lit (Word8 (n2w 5))],
                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                      [App (ast.Arith ast.And (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 35))],
                                        Lit (Word64 (n2w 255))],
                                    Lit (Word64 (n2w 0))]]],
                        Lit (Word8 (n2w 0))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v6")))],
                                                    Lit (Word64 (n2w 43))],
                                                Lit (Word64 (n2w 31))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Lit (Word8 (n2w 192))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 210)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
            (If
              (App (ast.Test ast.Equal (WordT W64))
                [App (ast.Arith ast.And (WordT W64))
                    [Lit (Word64 (n2w 281474976710655)),
                      App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]],
                  Lit (Word64 (n2w 0))])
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
                                                    [Ident («namespace».Short (implode (lit "v6")))],
                                                  Lit (Word64 (n2w 48))],
                                              Lit (Word64 (n2w 7))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Lit (Word8 (n2w 5))],
                      App (ast.Arith (ast.Shift Lsr) (WordT W8))
                        [App (ast.Arith ast.And (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
                                              Lit (Word64 (n2w 51))],
                                          Lit (Word64 (n2w 255))],
                                      Lit (Word64 (n2w 0))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v6")))],
                                                      Lit (Word64 (n2w 59))],
                                                  Lit (Word64 (n2w 31))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 224))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 210)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.And (WordT W64))
                      [Lit (Word64 (n2w 18446744073709486080)),
                        App (ast.Arith ast.Xor (WordT W64))
                          [Lit (Word64 (n2w 18446744073709551615)),
                            App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]]],
                    Lit (Word64 (n2w 0))])
                (Con (some («namespace».Short (implode (lit "::"))))
                  [App (ast.Arith ast.Or (WordT W8))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith ast.And (WordT W64))
                                              [App (ast.Arith ast.Xor (WordT W64))
                                                  [Lit (Word64 (n2w 18446744073709551615)),
                                                    App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v6")))]],
                                                Lit (Word64 (n2w 7))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Lit (Word8 (n2w 5))],
                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                          [App (ast.Arith ast.And (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                              [App (ast.Arith ast.Xor (WordT W64))
                                                  [Lit (Word64 (n2w 18446744073709551615)),
                                                    App (FromTo IntT (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v6")))]],
                                                Lit (Word64 (n2w 3))],
                                            Lit (Word64 (n2w 255))],
                                        Lit (Word64 (n2w 0))]]],
                            Lit (Word8 (n2w 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.Xor (WordT W64))
                                                          [Lit (Word64 (n2w 18446744073709551615)),
                                                            App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v6")))]],
                                                        Lit (Word64 (n2w 11))],
                                                    Lit (Word64 (n2w 31))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 128))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (Word8 (n2w 146)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                (If
                  (App (ast.Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [Lit (Word64 (n2w 18446744069414649855)),
                          App (ast.Arith ast.Xor (WordT W64))
                            [Lit (Word64 (n2w 18446744073709551615)),
                              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]]],
                      Lit (Word64 (n2w 0))])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith ast.Or (WordT W8))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                    [App (FromTo (WordT W64) IntT)
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith ast.And (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                        [Lit (Word64 (n2w 18446744073709551615)),
                                                          App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))]],
                                                      Lit (Word64 (n2w 16))],
                                                  Lit (Word64 (n2w 7))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 5))],
                          App (ast.Arith (ast.Shift Lsr) (WordT W8))
                            [App (ast.Arith ast.And (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                                [App (ast.Arith ast.Xor (WordT W64))
                                                    [Lit (Word64 (n2w 18446744073709551615)),
                                                      App (FromTo IntT (WordT W64))
                                                        [Ident («namespace».Short (implode (lit "v6")))]],
                                                  Lit (Word64 (n2w 19))],
                                              Lit (Word64 (n2w 255))],
                                          Lit (Word64 (n2w 0))]]],
                              Lit (Word8 (n2w 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App (ast.Arith ast.Or (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Xor (WordT W64))
                                                            [Lit (Word64 (n2w 18446744073709551615)),
                                                              App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v6")))]],
                                                          Lit (Word64 (n2w 27))],
                                                      Lit (Word64 (n2w 31))],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Lit (Word8 (n2w 160))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 146)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                  (If
                    (App (ast.Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [Lit (Word64 (n2w 18446462603027808255)),
                            App (ast.Arith ast.Xor (WordT W64))
                              [Lit (Word64 (n2w 18446744073709551615)),
                                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]]],
                        Lit (Word64 (n2w 0))])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [App (ast.Arith ast.Or (WordT W8))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.Xor (WordT W64))
                                                          [Lit (Word64 (n2w 18446744073709551615)),
                                                            App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v6")))]],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 7))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Lit (Word8 (n2w 5))],
                            App (ast.Arith (ast.Shift Lsr) (WordT W8))
                              [App (ast.Arith ast.And (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                                  [App (ast.Arith ast.Xor (WordT W64))
                                                      [Lit (Word64 (n2w 18446744073709551615)),
                                                        App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))]],
                                                    Lit (Word64 (n2w 35))],
                                                Lit (Word64 (n2w 255))],
                                            Lit (Word64 (n2w 0))]]],
                                Lit (Word8 (n2w 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.Xor (WordT W64))
                                                              [Lit (Word64 (n2w 18446744073709551615)),
                                                                App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v6")))]],
                                                            Lit (Word64 (n2w 43))],
                                                        Lit (Word64 (n2w 31))],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Lit (Word8 (n2w 192))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (Word8 (n2w 146)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                    (If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 281474976710655)),
                              App (ast.Arith ast.Xor (WordT W64))
                                [Lit (Word64 (n2w 18446744073709551615)),
                                  App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]]],
                          Lit (Word64 (n2w 0))])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [App (ast.Arith ast.Or (WordT W8))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.And (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith ast.Xor (WordT W64))
                                                            [Lit (Word64 (n2w 18446744073709551615)),
                                                              App (FromTo IntT (WordT W64))
                                                                [Ident («namespace».Short (implode (lit "v6")))]],
                                                          Lit (Word64 (n2w 48))],
                                                      Lit (Word64 (n2w 7))],
                                                  Lit (Word64 (n2w 0))]]],
                                      Lit (Word8 (n2w 0))],
                                  Lit (Word8 (n2w 5))],
                              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                [App (ast.Arith ast.And (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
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
                                                    [App (ast.Arith ast.Xor (WordT W64))
                                                        [Lit (Word64 (n2w 18446744073709551615)),
                                                          App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))]],
                                                      Lit (Word64 (n2w 51))],
                                                  Lit (Word64 (n2w 255))],
                                              Lit (Word64 (n2w 0))]]],
                                  Lit (Word8 (n2w 0))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [App (ast.Arith ast.Or (WordT W8))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith ast.And (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Xor (WordT W64))
                                                                [Lit (Word64 (n2w 18446744073709551615)),
                                                                  App (FromTo IntT (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v6")))]],
                                                              Lit (Word64 (n2w 59))],
                                                          Lit (Word64 (n2w 31))],
                                                      Lit (Word64 (n2w 0))]]],
                                          Lit (Word8 (n2w 0))],
                                      Lit (Word8 (n2w 224))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (Word8 (n2w 146)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Mat
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "encodebitmask"))),
                            App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))]])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith ast.Or (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                              [Ident («namespace».Short (implode (lit "v6")))],
                                                            Lit (Word64 (n2w 7))],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Lit (Word8 (n2w 5))],
                                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                      [App (ast.Arith ast.And (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v7")))],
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
                                                              [Ident («namespace».Short (implode (lit "v6")))],
                                                            Lit (Word64 (n2w 3))],
                                                        Lit (Word64 (n2w 255))],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App (ast.Arith ast.Or (WordT W8))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [App (FromTo (WordT W64) IntT)
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                          [App (ast.Arith ast.And (WordT W64))
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (FromTo IntT (WordT W64))
                                                                      [Ident («namespace».Short (implode (lit "v6")))],
                                                                    Lit (Word64 (n2w 11))],
                                                                Lit (Word64 (n2w 31))],
                                                            Lit (Word64 (n2w 0))]]],
                                                Lit (Word8 (n2w 0))],
                                            Lit (Word8 (n2w 128))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (Word8 (n2w 242)),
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
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v6")))],
                                                                                Lit (Word64 (n2w 16))],
                                                                            Lit (Word64 (n2w 7))],
                                                                        Lit (Word64 (n2w 0))]]],
                                                            Lit (Word8 (n2w 0))],
                                                        Lit (Word8 (n2w 5))],
                                                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                      [App (ast.Arith ast.And (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                              [App (FromTo IntT (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v7")))],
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
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6")))],
                                                                            Lit (Word64 (n2w 19))],
                                                                        Lit (Word64 (n2w 255))],
                                                                    Lit (Word64 (n2w 0))]]],
                                                        Lit (Word8 (n2w 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App (ast.Arith ast.Or (WordT W8))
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
                                                                                            (implode (lit "v6")))],
                                                                                    Lit (Word64 (n2w 27))],
                                                                                Lit (Word64 (n2w 31))],
                                                                            Lit (Word64 (n2w 0))]]],
                                                                Lit (Word8 (n2w 0))],
                                                            Lit (Word8 (n2w 160))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Lit (Word8 (n2w 242)),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                                          (lit "v6")))],
                                                                                                Lit (Word64 (n2w 32))],
                                                                                            Lit (Word64 (n2w 7))],
                                                                                        Lit (Word64 (n2w 0))]]],
                                                                            Lit (Word8 (n2w 0))],
                                                                        Lit (Word8 (n2w 5))],
                                                                    App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                                      [App (ast.Arith ast.And (WordT W8))
                                                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                              [App (FromTo IntT (WordT W8))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v7")))],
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
                                                                                          [App (FromTo IntT (WordT W64))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v6")))],
                                                                                            Lit (Word64 (n2w 35))],
                                                                                        Lit (Word64 (n2w 255))],
                                                                                    Lit (Word64 (n2w 0))]]],
                                                                        Lit (Word8 (n2w 0))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [App (ast.Arith ast.Or (WordT W8))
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
                                                                                                                "v6")))],
                                                                                                    Lit
                                                                                                      (Word64
                                                                                                        (n2w 43))],
                                                                                                Lit (Word64 (n2w 31))],
                                                                                            Lit (Word64 (n2w 0))]]],
                                                                                Lit (Word8 (n2w 0))],
                                                                            Lit (Word8 (n2w 192))],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Lit (Word8 (n2w 242)),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [App (ast.Arith ast.Or (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [App
                                                                                                  (FromTo (WordT W64)
                                                                                                    IntT)
                                                                                                  [App
                                                                                                      (ast.Arith
                                                                                                        (ast.Shift Lsr)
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
                                                                                                                            "v6")))],
                                                                                                                Lit
                                                                                                                  (Word64
                                                                                                                    (n2w
                                                                                                                      48))],
                                                                                                            Lit
                                                                                                              (Word64
                                                                                                                (n2w
                                                                                                                  7))],
                                                                                                        Lit
                                                                                                          (Word64
                                                                                                            (n2w 0))]]],
                                                                                            Lit (Word8 (n2w 0))],
                                                                                        Lit (Word8 (n2w 5))],
                                                                                    App
                                                                                      (ast.Arith (ast.Shift Lsr)
                                                                                        (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith ast.And (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v7")))],
                                                                                                Lit (Word8 (n2w 3))],
                                                                                            Lit (Word8 (n2w 248))],
                                                                                        Lit (Word8 (n2w 3))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [App (FromTo (WordT W64) IntT)
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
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
                                                                                                              (FromTo
                                                                                                                IntT
                                                                                                                (WordT
                                                                                                                  W64))
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v6")))],
                                                                                                            Lit
                                                                                                              (Word64
                                                                                                                (n2w
                                                                                                                  51))],
                                                                                                        Lit
                                                                                                          (Word64
                                                                                                            (n2w 255))],
                                                                                                    Lit
                                                                                                      (Word64
                                                                                                        (n2w 0))]]],
                                                                                        Lit (Word8 (n2w 0))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [App (ast.Arith ast.Or (WordT W8))
                                                                                          [App
                                                                                              (ast.Arith (ast.Shift Lsl)
                                                                                                (WordT W8))
                                                                                              [App
                                                                                                  (FromTo IntT
                                                                                                    (WordT W8))
                                                                                                  [App
                                                                                                      (FromTo
                                                                                                        (WordT W64)
                                                                                                        IntT)
                                                                                                      [App
                                                                                                          (ast.Arith
                                                                                                            (ast.Shift
                                                                                                              Lsr)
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
                                                                                                                                "v6")))],
                                                                                                                    Lit
                                                                                                                      (Word64
                                                                                                                        (n2w
                                                                                                                          59))],
                                                                                                                Lit
                                                                                                                  (Word64
                                                                                                                    (n2w
                                                                                                                      31))],
                                                                                                            Lit
                                                                                                              (Word64
                                                                                                                (n2w
                                                                                                                  0))]]],
                                                                                                Lit (Word8 (n2w 0))],
                                                                                            Lit (Word8 (n2w 224))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Lit (Word8 (n2w 242)),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]]]]]]]]]]]]]]]),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App (ast.Arith ast.Or (WordT W8))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                  [App (ast.Arith ast.And (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v7")))],
                                                            Lit (Word8 (n2w 3))],
                                                        Lit (Word8 (n2w 248))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 224))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith ast.Or (WordT W8))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                                Lit (Word8 (n2w 252))],
                                                            Lit (Word8 (n2w 2))],
                                                        Lit (Word8 (n2w 2))],
                                                    Lit (Word8 (n2w 3))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                              [App (ast.Arith ast.And (WordT W8))
                                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                                    Lit (Word8 (n2w 128))],
                                                                Lit (Word8 (n2w 7))],
                                                            Lit (Word8 (n2w 6))],
                                                        App (ast.Arith (ast.Shift Lsr) (WordT W8))
                                                          [App (ast.Arith ast.And (WordT W8))
                                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                                Lit (Word8 (n2w 252))],
                                                            Lit (Word8 (n2w 2))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 178)),
                                                        Con (some («namespace».Short (implode (lit "[]"))))
                                                          []]]]])])])]))))))))))

/- HOL4: arm8Prog_env_9 = write «arm8_enc_const» arm8_enc_const_v arm8Prog_env_8 -/
def arm8Prog_env_9 : sem_env v := write (implode (lit "arm8_enc_const")) arm8_enc_const_v arm8Prog_env_8

/- HOL4: arm8_enc_Skip = arm8_enc (Inst Skip) -/
def arm8_enc_Skip : List (word (Fin 8)) := arm8_enc (Inst Skip)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def arm8_enc_skip_v : v := (HOL.Aux.specPick fun x => LIST_TYPE WORD arm8_enc_Skip x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env arm8Prog_env_9 (merge_env arm7Prog_env_79 init_env))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Lit (Word8 (n2w 31)),
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (Word8 (n2w 32)),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 3)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 213)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 31)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 32)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 3)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (Word8 (n2w 213)), Con (some («namespace».Short (implode (lit "[]")))) []]]]]) →
          refs' = [])).val

/- HOL4: arm8Prog_env_10 = write «arm8_enc_skip» arm8_enc_skip_v arm8Prog_env_9 -/
def arm8Prog_env_10 : sem_env v := write (implode (lit "arm8_enc_skip")) arm8_enc_skip_v arm8Prog_env_9

/- HOL4: arm8Prog_env_11 =
  write_cons «Badcode» (1,TypeStamp «Badcode» 71 1) (write_cons «Arm8» (1,TypeStamp «Arm8» 71 0) arm8Prog_env_10) -/
def arm8Prog_env_11 : sem_env v :=
  write_cons (implode (lit "Badcode")) (1, TypeStamp (implode (lit "Badcode")) 71 1)
    (write_cons (implode (lit "Arm8")) (1, TypeStamp (implode (lit "Arm8")) 71 0) arm8Prog_env_10)

/- HOL4: arm8_enc_loc_v =
  Closure (merge_env arm8Prog_env_11 (merge_env arm7Prog_env_79 init_env)) «v4»
    (Fun «v3»
       (If
          (Log Andalso
             (App Opapp
                [App Opapp [Var (Short «word_le_1»); Lit (Word64 0xFFFFFFFFFFF80000w)];
                 App (FromTo IntT (WordT W64)) [Var (Short «v3»)]])
             (App Opapp
                [App Opapp [Var (Short «word_le_1»); App (FromTo IntT (WordT W64)) [Var (Short «v3»)]];
                 Lit (Word64 0x7FFFFw)]))
          (Mat
             (If
                (App (Test Equal (WordT W64))
                   [App (Arith Or (WordT W64))
                      [If
                         (App (Test Equal (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 20w)];
                                   Lit (Word64 1w)]; Lit (Word64 43w)]; Lit (Word64 0x80000000000w)])
                         (Lit (Word64 0xFFFFFFFFFFE00000w)) (Lit (Word64 0w));
                       App (Arith And (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 0x1FFFFFw)]];
                    App (FromTo IntT (WordT W64)) [Var (Short «v3»)]])
                (Con (SOME (Short «Arm8»))
                   [App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 3w)]; Lit (Word64 32w)];
                          Lit (Word64 29w)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 2w)];
                                   Lit (Word64 0x7FFFFw)]; Lit (Word64 32w)]; Lit (Word64 5w)];
                          App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                     [App (FromTo (WordT W8) IntT)
                                        [App (Arith And (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                                            Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                             Lit (Word64 0x1000000000000000w)]]]])
                (Con (SOME (Short «Badcode»))
                   [Con (SOME (Short «::»))
                      [Lit (Char #"A");
                       Con (SOME (Short «::»))
                         [Lit (Char #"d");
                          Con (SOME (Short «::»))
                            [Lit (Char #"d");
                             Con (SOME (Short «::»))
                               [Lit (Char #"r");
                                Con (SOME (Short «::»))
                                  [Lit (Char #"e");
                                   Con (SOME (Short «::»))
                                     [Lit (Char #"s");
                                      Con (SOME (Short «::»)) [Lit (Char #"s"); Con (SOME (Short «[]»)) []]]]]]]]]))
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
                       [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])])
          (Con (SOME (Short «::»))
             [App (Arith (Shift Lsr) (WordT W8))
                [App (Arith And (WordT W8))
                   [App (Arith (Shift Lsl) (WordT W8)) [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 3w)];
                    Lit (Word8 248w)]; Lit (Word8 3w)];
              Con (SOME (Short «::»))
                [Lit (Word8 0w);
                 Con (SOME (Short «::»))
                   [Lit (Word8 0w);
                    Con (SOME (Short «::»))
                      [Lit (Word8 16w);
                       Con (SOME (Short «::»))
                         [App (Arith Or (WordT W8))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 7w)];
                                            Lit (Word64 0w)]]]; Lit (Word8 0w)]; Lit (Word8 5w)]; Lit (Word8 26w)];
                          Con (SOME (Short «::»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 3w)];
                                            Lit (Word64 255w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                             Con (SOME (Short «::»))
                               [App (Arith Or (WordT W8))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith And (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v3»)]; Lit (Word64 11w)];
                                                  Lit (Word64 31w)]; Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                   Lit (Word8 128w)];
                                Con (SOME (Short «::»))
                                  [Lit (Word8 242w);
                                   Con (SOME (Short «::»))
                                     [App (Arith Or (WordT W8))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (Arith (Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                 [App (FromTo (WordT W64) IntT)
                                                    [App (Arith (Shift Lsr) (WordT W64))
                                                       [App (Arith And (WordT W64))
                                                          [App (Arith (Shift Lsr) (WordT W64))
                                                             [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                              Lit (Word64 16w)]; Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                               Lit (Word8 0w)]; Lit (Word8 5w)]; Lit (Word8 26w)];
                                      Con (SOME (Short «::»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [App (Arith And (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                           Lit (Word64 19w)]; Lit (Word64 255w)]; Lit (Word64 0w)]]];
                                            Lit (Word8 0w)];
                                         Con (SOME (Short «::»))
                                           [App (Arith Or (WordT W8))
                                              [App (Arith (Shift Lsl) (WordT W8))
                                                 [App (FromTo IntT (WordT W8))
                                                    [App (FromTo (WordT W64) IntT)
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (Arith And (WordT W64))
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                 Lit (Word64 27w)]; Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                                  Lit (Word8 0w)]; Lit (Word8 160w)];
                                            Con (SOME (Short «::»))
                                              [Lit (Word8 242w);
                                               Con (SOME (Short «::»))
                                                 [App (Arith Or (WordT W8))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (Arith (Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                             [App (FromTo (WordT W64) IntT)
                                                                [App (Arith (Shift Lsr) (WordT W64))
                                                                   [App (Arith And (WordT W64))
                                                                      [App (Arith (Shift Lsr) (WordT W64))
                                                                         [App (FromTo IntT (WordT W64))
                                                                            [Var (Short «v3»)]; Lit (Word64 32w)];
                                                                       Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                                           Lit (Word8 0w)]; Lit (Word8 5w)]; Lit (Word8 26w)];
                                                  Con (SOME (Short «::»))
                                                    [App (Arith (Shift Lsl) (WordT W8))
                                                       [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                             [App (Arith (Shift Lsr) (WordT W64))
                                                                [App (Arith And (WordT W64))
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64)) [Var (Short «v3»)];
                                                                       Lit (Word64 35w)]; Lit (Word64 255w)];
                                                                 Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                     Con (SOME (Short «::»))
                                                       [App (Arith Or (WordT W8))
                                                          [App (Arith (Shift Lsl) (WordT W8))
                                                             [App (FromTo IntT (WordT W8))
                                                                [App (FromTo (WordT W64) IntT)
                                                                   [App (Arith (Shift Lsr) (WordT W64))
                                                                      [App (Arith And (WordT W64))
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                               [Var (Short «v3»)]; Lit (Word64 43w)];
                                                                          Lit (Word64 31w)]; Lit (Word64 0w)]]];
                                                              Lit (Word8 0w)]; Lit (Word8 192w)];
                                                        Con (SOME (Short «::»))
                                                          [Lit (Word8 242w);
                                                           Con (SOME (Short «::»))
                                                             [App (Arith Or (WordT W8))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (Arith (Shift Lsl) (WordT W8))
                                                                      [App (FromTo IntT (WordT W8))
                                                                         [App (FromTo (WordT W64) IntT)
                                                                            [App (Arith (Shift Lsr) (WordT W64))
                                                                               [App (Arith And (WordT W64))
                                                                                  [App (Arith (Shift Lsr) (WordT W64))
                                                                                     [App (FromTo IntT (WordT W64))
                                                                                        [Var (Short «v3»)];
                                                                                      Lit (Word64 48w)];
                                                                                   Lit (Word64 7w)]; Lit (Word64 0w)]]];
                                                                       Lit (Word8 0w)]; Lit (Word8 5w)];
                                                                 Lit (Word8 26w)];
                                                              Con (SOME (Short «::»))
                                                                [App (Arith (Shift Lsl) (WordT W8))
                                                                   [App (FromTo IntT (WordT W8))
                                                                      [App (FromTo (WordT W64) IntT)
                                                                         [App (Arith (Shift Lsr) (WordT W64))
                                                                            [App (Arith And (WordT W64))
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (FromTo IntT (WordT W64))
                                                                                     [Var (Short «v3»)];
                                                                                   Lit (Word64 51w)]; Lit (Word64 255w)];
                                                                             Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                                 Con (SOME (Short «::»))
                                                                   [App (Arith Or (WordT W8))
                                                                      [App (Arith (Shift Lsl) (WordT W8))
                                                                         [App (FromTo IntT (WordT W8))
                                                                            [App (FromTo (WordT W64) IntT)
                                                                               [App (Arith (Shift Lsr) (WordT W64))
                                                                                  [App (Arith And (WordT W64))
                                                                                     [App
                                                                                        (Arith (Shift Lsr) (WordT W64))
                                                                                        [App (FromTo IntT (WordT W64))
                                                                                           [Var (Short «v3»)];
                                                                                         Lit (Word64 59w)];
                                                                                      Lit (Word64 31w)];
                                                                                   Lit (Word64 0w)]]]; Lit (Word8 0w)];
                                                                       Lit (Word8 224w)];
                                                                    Con (SOME (Short «::»))
                                                                      [Lit (Word8 242w);
                                                                       Con (SOME (Short «::»))
                                                                         [App (Arith Or (WordT W8))
                                                                            [App (Arith (Shift Lsl) (WordT W8))
                                                                               [App (Arith (Shift Lsr) (WordT W8))
                                                                                  [App (Arith And (WordT W8))
                                                                                     [App (Arith (Shift Lsl) (WordT W8))
                                                                                        [App (FromTo IntT (WordT W8))
                                                                                           [Var (Short «v4»)];
                                                                                         Lit (Word8 3w)];
                                                                                      Lit (Word8 56w)]; Lit (Word8 3w)];
                                                                                Lit (Word8 5w)];
                                                                             App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (FromTo IntT (WordT W8))
                                                                                        [Var (Short «v4»)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 248w)];
                                                                                Lit (Word8 3w)]];
                                                                          Con (SOME (Short «::»))
                                                                            [App (Arith (Shift Lsr) (WordT W8))
                                                                               [App (Arith And (WordT W8))
                                                                                  [App (Arith (Shift Lsl) (WordT W8))
                                                                                     [App (Arith (Shift Lsr) (WordT W8))
                                                                                        [App
                                                                                           (Arith (Shift Lsl) (WordT W8))
                                                                                           [App (FromTo IntT (WordT W8))
                                                                                              [Var (Short «v4»)];
                                                                                            Lit (Word8 3w)];
                                                                                         Lit (Word8 6w)];
                                                                                      Lit (Word8 3w)]; Lit (Word8 24w)];
                                                                                Lit (Word8 3w)];
                                                                             Con (SOME (Short «::»))
                                                                               [Lit (Word8 26w);
                                                                                Con (SOME (Short «::»))
                                                                                  [Lit (Word8 139w);
                                                                                   Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]]]]]]]))) -/
def arm8_enc_loc_v : v :=
  Closure (merge_env arm8Prog_env_11 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (If
        (Log Andalso
          (App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "word_le_1"))), Lit (Word64 (n2w 18446744073709027328))],
              App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))]])
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "word_le_1"))),
                  App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))]],
              Lit (Word64 (n2w 524287))]))
        (Mat
          (If
            (App (ast.Test ast.Equal (WordT W64))
              [App (ast.Arith ast.Or (WordT W64))
                  [If
                      (App (ast.Test ast.Equal (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                      Lit (Word64 (n2w 20))],
                                  Lit (Word64 (n2w 1))],
                              Lit (Word64 (n2w 43))],
                          Lit (Word64 (n2w 8796093022208))])
                      (Lit (Word64 (n2w 18446744073707454464))) (Lit (Word64 (n2w 0))),
                    App (ast.Arith ast.And (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                        Lit (Word64 (n2w 2097151))]],
                App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))]])
            (Con (some («namespace».Short (implode (lit "Arm8"))))
              [App (ast.Arith ast.Or (WordT W64))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word64 (n2w 3))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 29))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word64 (n2w 2))],
                                    Lit (Word64 (n2w 524287))],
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
                                                      [Ident («namespace».Short (implode (lit "v4")))],
                                                    Lit (Word8 (n2w 3))],
                                                Lit (Word8 (n2w 248))]]],
                                    Lit (Word64 (n2w 3))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 1152921504606846976))]]]])
            (Con (some («namespace».Short (implode (lit "Badcode"))))
              [Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (ast.Char (CHR 65)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (ast.Char (CHR 100)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (ast.Char (CHR 100)),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Lit (ast.Char (CHR 114)),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (ast.Char (CHR 101)),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (ast.Char (CHR 115)),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (ast.Char (CHR 115)),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]))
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
                            [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])])
        (Con (some («namespace».Short (implode (lit "::"))))
          [App (ast.Arith (ast.Shift Lsr) (WordT W8))
              [App (ast.Arith ast.And (WordT W8))
                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                        Lit (Word8 (n2w 3))],
                    Lit (Word8 (n2w 248))],
                Lit (Word8 (n2w 3))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Lit (Word8 (n2w 0)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (Word8 (n2w 0)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Lit (Word8 (n2w 16)),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [App (ast.Arith ast.Or (WordT W8))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith ast.And (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 7))],
                                                    Lit (Word64 (n2w 0))]]],
                                        Lit (Word8 (n2w 0))],
                                    Lit (Word8 (n2w 5))],
                                Lit (Word8 (n2w 26))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8))
                                      [App (FromTo (WordT W64) IntT)
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith ast.And (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word64 (n2w 3))],
                                                    Lit (Word64 (n2w 255))],
                                                Lit (Word64 (n2w 0))]]],
                                    Lit (Word8 (n2w 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App (ast.Arith ast.Or (WordT W8))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                          [App (FromTo IntT (WordT W8))
                                              [App (FromTo (WordT W64) IntT)
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (ast.Arith ast.And (WordT W64))
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (FromTo IntT (WordT W64))
                                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                                Lit (Word64 (n2w 11))],
                                                            Lit (Word64 (n2w 31))],
                                                        Lit (Word64 (n2w 0))]]],
                                            Lit (Word8 (n2w 0))],
                                        Lit (Word8 (n2w 128))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Lit (Word8 (n2w 242)),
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
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v3")))],
                                                                            Lit (Word64 (n2w 16))],
                                                                        Lit (Word64 (n2w 7))],
                                                                    Lit (Word64 (n2w 0))]]],
                                                        Lit (Word8 (n2w 0))],
                                                    Lit (Word8 (n2w 5))],
                                                Lit (Word8 (n2w 26))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                      [App (FromTo (WordT W64) IntT)
                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                              [App (ast.Arith ast.And (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v3")))],
                                                                        Lit (Word64 (n2w 19))],
                                                                    Lit (Word64 (n2w 255))],
                                                                Lit (Word64 (n2w 0))]]],
                                                    Lit (Word8 (n2w 0))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App (ast.Arith ast.Or (WordT W8))
                                                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                          [App (FromTo IntT (WordT W8))
                                                              [App (FromTo (WordT W64) IntT)
                                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                      [App (ast.Arith ast.And (WordT W64))
                                                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                              [App (FromTo IntT (WordT W64))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v3")))],
                                                                                Lit (Word64 (n2w 27))],
                                                                            Lit (Word64 (n2w 31))],
                                                                        Lit (Word64 (n2w 0))]]],
                                                            Lit (Word8 (n2w 0))],
                                                        Lit (Word8 (n2w 160))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Lit (Word8 (n2w 242)),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [App (ast.Arith ast.Or (WordT W8))
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                          [App (FromTo IntT (WordT W64))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v3")))],
                                                                                            Lit (Word64 (n2w 32))],
                                                                                        Lit (Word64 (n2w 7))],
                                                                                    Lit (Word64 (n2w 0))]]],
                                                                        Lit (Word8 (n2w 0))],
                                                                    Lit (Word8 (n2w 5))],
                                                                Lit (Word8 (n2w 26))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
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
                                                                                                (implode (lit "v3")))],
                                                                                        Lit (Word64 (n2w 35))],
                                                                                    Lit (Word64 (n2w 255))],
                                                                                Lit (Word64 (n2w 0))]]],
                                                                    Lit (Word8 (n2w 0))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App (ast.Arith ast.Or (WordT W8))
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
                                                                                                          (lit "v3")))],
                                                                                                Lit (Word64 (n2w 43))],
                                                                                            Lit (Word64 (n2w 31))],
                                                                                        Lit (Word64 (n2w 0))]]],
                                                                            Lit (Word8 (n2w 0))],
                                                                        Lit (Word8 (n2w 192))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (Word8 (n2w 242)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [App (ast.Arith ast.Or (WordT W8))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                                  [App
                                                                                      (ast.Arith (ast.Shift Lsl)
                                                                                        (WordT W8))
                                                                                      [App (FromTo IntT (WordT W8))
                                                                                          [App (FromTo (WordT W64) IntT)
                                                                                              [App
                                                                                                  (ast.Arith
                                                                                                    (ast.Shift Lsr)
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
                                                                                                              (FromTo
                                                                                                                IntT
                                                                                                                (WordT
                                                                                                                  W64))
                                                                                                              [Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v3")))],
                                                                                                            Lit
                                                                                                              (Word64
                                                                                                                (n2w
                                                                                                                  48))],
                                                                                                        Lit
                                                                                                          (Word64
                                                                                                            (n2w 7))],
                                                                                                    Lit
                                                                                                      (Word64
                                                                                                        (n2w 0))]]],
                                                                                        Lit (Word8 (n2w 0))],
                                                                                    Lit (Word8 (n2w 5))],
                                                                                Lit (Word8 (n2w 26))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [App
                                                                                  (ast.Arith (ast.Shift Lsl) (WordT W8))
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
                                                                                                                    "v3")))],
                                                                                                        Lit
                                                                                                          (Word64
                                                                                                            (n2w 51))],
                                                                                                    Lit
                                                                                                      (Word64
                                                                                                        (n2w 255))],
                                                                                                Lit (Word64 (n2w 0))]]],
                                                                                    Lit (Word8 (n2w 0))],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [App (ast.Arith ast.Or (WordT W8))
                                                                                      [App
                                                                                          (ast.Arith (ast.Shift Lsl)
                                                                                            (WordT W8))
                                                                                          [App (FromTo IntT (WordT W8))
                                                                                              [App
                                                                                                  (FromTo (WordT W64)
                                                                                                    IntT)
                                                                                                  [App
                                                                                                      (ast.Arith
                                                                                                        (ast.Shift Lsr)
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
                                                                                                                            "v3")))],
                                                                                                                Lit
                                                                                                                  (Word64
                                                                                                                    (n2w
                                                                                                                      59))],
                                                                                                            Lit
                                                                                                              (Word64
                                                                                                                (n2w
                                                                                                                  31))],
                                                                                                        Lit
                                                                                                          (Word64
                                                                                                            (n2w 0))]]],
                                                                                            Lit (Word8 (n2w 0))],
                                                                                        Lit (Word8 (n2w 224))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (Word8 (n2w 242)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [App
                                                                                              (ast.Arith ast.Or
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
                                                                                                            ast.And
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
                                                                                                                (n2w
                                                                                                                  56))],
                                                                                                        Lit
                                                                                                          (Word8
                                                                                                            (n2w 3))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 5))],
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
                                                                                                            (n2w 248))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))]],
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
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
                                                                                                                                "v4")))],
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
                                                                                                            (n2w 24))],
                                                                                                    Lit
                                                                                                      (Word8 (n2w 3))],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "::"))))
                                                                                                  [Lit (Word8 (n2w 26)),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "::"))))
                                                                                                      [Lit
                                                                                                          (Word8
                                                                                                            (n2w 139)),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "[]"))))
                                                                                                          []]]]]]]]]]]]]]]]]]]]]]]]])))

/- HOL4: arm8Prog_env_12 = write «arm8_enc_loc» arm8_enc_loc_v arm8Prog_env_11 -/
def arm8Prog_env_12 : sem_env v := write (implode (lit "arm8_enc_loc")) arm8_enc_loc_v arm8Prog_env_11

/- HOL4: arm8_enc_call_v =
  Closure (merge_env arm8Prog_env_12 (merge_env arm7Prog_env_79 init_env)) «v3»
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
                    Lit (Word64 32w)]; Lit (Word64 0x9400000000000000w)]])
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
                       [App (Arith And (WordT W64)) [Var (Short «v1»); Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
               Lit (Word8 0w)];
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
def arm8_enc_call_v : v :=
  Closure (merge_env arm8Prog_env_12 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v3"))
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
                Lit (Word64 (n2w 10664523917613334528))]])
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

/- HOL4: arm8Prog_env_13 = write «arm8_enc_call» arm8_enc_call_v arm8Prog_env_12 -/
def arm8Prog_env_13 : sem_env v := write (implode (lit "arm8_enc_call")) arm8_enc_call_v arm8Prog_env_12

/- HOL4: arm8_enc_jumpcmp_nottest_imm_v =
  Closure (merge_env arm8Prog_env_13 (merge_env arm7Prog_env_79 init_env)) «v12»
    (Fun «v10»
       (Fun «v11»
          (App ListAppend
             [Mat
                (Mat (App Opapp [Var (Short «encodebitmask»); App (FromTo IntT (WordT W64)) [Var (Short «v10»)]])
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v12»)];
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
                                            Lit (Word64 0xF200001F00000000w)]]]]])])])])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v11»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v11»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v11»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v11»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000100000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v8»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v8»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v8»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v8»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v8»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v9»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_nottest_imm_v : v :=
  Closure (merge_env arm8Prog_env_13 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v11"))
        (App ListAppend
          [Mat
              (Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "encodebitmask"))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v10")))]])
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
                                                                                    (implode (lit "v12")))],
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
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v4"))),
                                                                            Lit (Word8 (n2w 128))]]],
                                                                Lit (Word64 (n2w 7))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 22))],
                                                    Lit (Word64 (n2w 17437937890322546688))]]]]])])])])
              [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v6"))),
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v11")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v11")))],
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
                                                [Ident («namespace».Short (implode (lit "v11")))],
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
                                              [Ident («namespace».Short (implode (lit "v11")))],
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
              [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v8"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v8"))),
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
                                                    [Ident («namespace».Short (implode (lit "v8"))),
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
                                                        [Ident («namespace».Short (implode (lit "v8"))),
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
                                                            [Ident («namespace».Short (implode (lit "v8"))),
                                                              Lit (Word64 (n2w 56))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 1095216660480))],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v9"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_14 = write «arm8_enc_jumpcmp_nottest_imm» arm8_enc_jumpcmp_nottest_imm_v arm8Prog_env_13 -/
def arm8Prog_env_14 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_nottest_imm")) arm8_enc_jumpcmp_nottest_imm_v arm8Prog_env_13

/- HOL4: arm8_enc_jumpcmp_notless_imm_v =
  Closure (merge_env arm8Prog_env_14 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (App ListAppend
             [Mat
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
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)];
                                Lit (Word64 32w)]; Lit (Word64 10w)];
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
                                Lit (Word64 5w)]; Lit (Word64 0xF100001F00000000w)]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)]; Lit (Word64 0xF140001F00000000w)]]])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000A00000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_notless_imm_v : v :=
  Closure (merge_env arm8Prog_env_14 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (App ListAppend
          [Mat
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 5))],
                            Lit (Word64 (n2w 17365880296284618752))]]])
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
                                                            [Ident («namespace».Short (implode (lit "v7")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))]]],
                                          Lit (Word64 (n2w 3))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 5))],
                              Lit (Word64 (n2w 17383894694794100736))]]])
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 97)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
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
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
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
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 18446744073709551612))],
                                        Lit (Word64 (n2w 2))],
                                    Lit (Word64 (n2w 524287))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 5))],
                        Lit (Word64 (n2w 6052837942135619584))]])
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_15 = write «arm8_enc_jumpcmp_notless_imm» arm8_enc_jumpcmp_notless_imm_v arm8Prog_env_14 -/
def arm8Prog_env_15 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_notless_imm")) arm8_enc_jumpcmp_notless_imm_v arm8Prog_env_14

/- HOL4: arm8_enc_jumpcmp_notlower_imm_v =
  Closure (merge_env arm8Prog_env_15 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (App ListAppend
             [Mat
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
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)];
                                Lit (Word64 32w)]; Lit (Word64 10w)];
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
                                Lit (Word64 5w)]; Lit (Word64 0xF100001F00000000w)]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)]; Lit (Word64 0xF140001F00000000w)]]])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000200000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_notlower_imm_v : v :=
  Closure (merge_env arm8Prog_env_15 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (App ListAppend
          [Mat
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 5))],
                            Lit (Word64 (n2w 17365880296284618752))]]])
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
                                                            [Ident («namespace».Short (implode (lit "v7")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))]]],
                                          Lit (Word64 (n2w 3))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 5))],
                              Lit (Word64 (n2w 17383894694794100736))]]])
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 97)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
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
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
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
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 18446744073709551612))],
                                        Lit (Word64 (n2w 2))],
                                    Lit (Word64 (n2w 524287))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 5))],
                        Lit (Word64 (n2w 6052837907775881216))]])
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_16 = write «arm8_enc_jumpcmp_notlower_imm» arm8_enc_jumpcmp_notlower_imm_v arm8Prog_env_15 -/
def arm8Prog_env_16 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_notlower_imm")) arm8_enc_jumpcmp_notlower_imm_v arm8Prog_env_15

/- HOL4: arm8_enc_jumpcmp_notequal_imm_v =
  Closure (merge_env arm8Prog_env_16 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (App ListAppend
             [Mat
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
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)];
                                Lit (Word64 32w)]; Lit (Word64 10w)];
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
                                Lit (Word64 5w)]; Lit (Word64 0xF100001F00000000w)]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)]; Lit (Word64 0xF140001F00000000w)]]])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000100000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_notequal_imm_v : v :=
  Closure (merge_env arm8Prog_env_16 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (App ListAppend
          [Mat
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 5))],
                            Lit (Word64 (n2w 17365880296284618752))]]])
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
                                                            [Ident («namespace».Short (implode (lit "v7")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))]]],
                                          Lit (Word64 (n2w 3))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 5))],
                              Lit (Word64 (n2w 17383894694794100736))]]])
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 97)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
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
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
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
                                              [Ident («namespace».Short (implode (lit "v6")))],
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_17 = write «arm8_enc_jumpcmp_notequal_imm» arm8_enc_jumpcmp_notequal_imm_v arm8Prog_env_16 -/
def arm8Prog_env_17 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_notequal_imm")) arm8_enc_jumpcmp_notequal_imm_v arm8Prog_env_16

/- HOL4: arm8_enc_jumpcmp_test_imm_v =
  Closure (merge_env arm8Prog_env_17 (merge_env arm7Prog_env_79 init_env)) «v12»
    (Fun «v10»
       (Fun «v11»
          (App ListAppend
             [Mat
                (Mat (App Opapp [Var (Short «encodebitmask»); App (FromTo IntT (WordT W64)) [Var (Short «v10»)]])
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
                                                             [App (FromTo IntT (WordT W8)) [Var (Short «v12»)];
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
                                            Lit (Word64 0xF200001F00000000w)]]]]])])])])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v11»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v11»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v11»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v11»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000000000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
                [(Pcon (SOME (Short «Arm8»)) [Pvar «v8»],
                  Con (SOME (Short «::»))
                    [App (Arith (Shift Lsl) (WordT W8))
                       [App (FromTo IntT (WordT W8))
                          [App (FromTo (WordT W64) IntT)
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (Arith And (WordT W64)) [Var (Short «v8»); Lit (Word64 0xFF00000000w)];
                                 Lit (Word64 32w)]]]; Lit (Word8 0w)];
                     Con (SOME (Short «::»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8))
                             [App (FromTo (WordT W64) IntT)
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (Arith And (WordT W64))
                                      [App (Arith (Shift Lsl) (WordT W64))
                                         [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v8»); Lit (Word64 40w)];
                                          Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                           Lit (Word8 0w)];
                        Con (SOME (Short «::»))
                          [App (Arith (Shift Lsl) (WordT W8))
                             [App (FromTo IntT (WordT W8))
                                [App (FromTo (WordT W64) IntT)
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (Arith And (WordT W64))
                                         [App (Arith (Shift Lsl) (WordT W64))
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v8»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v8»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v9»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_test_imm_v : v :=
  Closure (merge_env arm8Prog_env_17 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v10"))
      (Fun (implode (lit "v11"))
        (App ListAppend
          [Mat
              (Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "encodebitmask"))),
                    App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v10")))]])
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
                                                                                    (implode (lit "v12")))],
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
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v4"))),
                                                                            Lit (Word8 (n2w 128))]]],
                                                                Lit (Word64 (n2w 7))],
                                                            Lit (Word64 (n2w 32))],
                                                        Lit (Word64 (n2w 22))],
                                                    Lit (Word64 (n2w 17437937890322546688))]]]]])])])])
              [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v6"))),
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])],
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v11")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v11")))],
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
                                                [Ident («namespace».Short (implode (lit "v11")))],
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
                                              [Ident («namespace».Short (implode (lit "v11")))],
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
              [(Pcon (some («namespace».Short (implode (lit "Arm8")))) [Pvar (implode (lit "v8"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                        [App (FromTo IntT (WordT W8))
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Ident («namespace».Short (implode (lit "v8"))),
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
                                                    [Ident («namespace».Short (implode (lit "v8"))),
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
                                                        [Ident («namespace».Short (implode (lit "v8"))),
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
                                                            [Ident («namespace».Short (implode (lit "v8"))),
                                                              Lit (Word64 (n2w 56))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 1095216660480))],
                                                  Lit (Word64 (n2w 32))]]],
                                      Lit (Word8 (n2w 0))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                (Pcon (some («namespace».Short (implode (lit "Badcode")))) [Pvar (implode (lit "v9"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (Word8 (n2w 0)),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (Word8 (n2w 0)),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (Word8 (n2w 0)),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_18 = write «arm8_enc_jumpcmp_test_imm» arm8_enc_jumpcmp_test_imm_v arm8Prog_env_17 -/
def arm8Prog_env_18 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_test_imm")) arm8_enc_jumpcmp_test_imm_v arm8Prog_env_17

/- HOL4: arm8_enc_jumpcmp_less_imm_v =
  Closure (merge_env arm8Prog_env_18 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (App ListAppend
             [Mat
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
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)];
                                Lit (Word64 32w)]; Lit (Word64 10w)];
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
                                Lit (Word64 5w)]; Lit (Word64 0xF100001F00000000w)]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)]; Lit (Word64 0xF140001F00000000w)]]])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000B00000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_less_imm_v : v :=
  Closure (merge_env arm8Prog_env_18 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (App ListAppend
          [Mat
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 5))],
                            Lit (Word64 (n2w 17365880296284618752))]]])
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
                                                            [Ident («namespace».Short (implode (lit "v7")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))]]],
                                          Lit (Word64 (n2w 3))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 5))],
                              Lit (Word64 (n2w 17383894694794100736))]]])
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 97)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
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
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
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
                                              [Ident («namespace».Short (implode (lit "v6")))],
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_19 = write «arm8_enc_jumpcmp_less_imm» arm8_enc_jumpcmp_less_imm_v arm8Prog_env_18 -/
def arm8Prog_env_19 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_less_imm")) arm8_enc_jumpcmp_less_imm_v arm8Prog_env_18

/- HOL4: arm8_enc_jumpcmp_lower_imm_v =
  Closure (merge_env arm8Prog_env_19 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (App ListAppend
             [Mat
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
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)];
                                Lit (Word64 32w)]; Lit (Word64 10w)];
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
                                Lit (Word64 5w)]; Lit (Word64 0xF100001F00000000w)]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)]; Lit (Word64 0xF140001F00000000w)]]])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000300000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_lower_imm_v : v :=
  Closure (merge_env arm8Prog_env_19 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (App ListAppend
          [Mat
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 5))],
                            Lit (Word64 (n2w 17365880296284618752))]]])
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
                                                            [Ident («namespace».Short (implode (lit "v7")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))]]],
                                          Lit (Word64 (n2w 3))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 5))],
                              Lit (Word64 (n2w 17383894694794100736))]]])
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 97)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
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
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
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
                                              [Ident («namespace».Short (implode (lit "v6")))],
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_20 = write «arm8_enc_jumpcmp_lower_imm» arm8_enc_jumpcmp_lower_imm_v arm8Prog_env_19 -/
def arm8Prog_env_20 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_lower_imm")) arm8_enc_jumpcmp_lower_imm_v arm8Prog_env_19

/- HOL4: arm8_enc_jumpcmp_equal_imm_v =
  Closure (merge_env arm8Prog_env_20 (merge_env arm7Prog_env_79 init_env)) «v7»
    (Fun «v5»
       (Fun «v6»
          (App ListAppend
             [Mat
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
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 4095w)];
                                Lit (Word64 32w)]; Lit (Word64 10w)];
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
                                Lit (Word64 5w)]; Lit (Word64 0xF100001F00000000w)]]])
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
                                                    [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 3w)];
                                                  Lit (Word8 248w)]]]; Lit (Word64 3w)]; Lit (Word64 32w)];
                                   Lit (Word64 5w)]; Lit (Word64 0xF140001F00000000w)]]])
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
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])];
              Mat
                (If
                   (App (Test Equal (WordT W64))
                      [App (Arith Add (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 0xFFFFFFFFFFFFFFFCw)];
                       App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Add (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                      Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                             Lit (Word64 2w)];
                          If
                            (App (Test Equal (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Add (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                            Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 20w)]; Lit (Word64 1w)];
                                   Lit (Word64 43w)]; Lit (Word64 0x80000000000w)]) (Lit (Word64 0xFFFFFFFFFFE00000w))
                            (Lit (Word64 0w))]])
                   (Con (SOME (Short «Arm8»))
                      [App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Add (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)];
                                         Lit (Word64 0xFFFFFFFFFFFFFFFCw)]; Lit (Word64 2w)]; Lit (Word64 0x7FFFFw)];
                                Lit (Word64 32w)]; Lit (Word64 5w)]; Lit (Word64 0x5400000000000000w)]])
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
                                                                         [Lit (Char #"l"); Con (SOME (Short «[]»)) []]]]]]]]]]]]]]]]]]]))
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
                                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 48w)];
                                             Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                              Lit (Word8 0w)];
                           Con (SOME (Short «::»))
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8))
                                   [App (FromTo (WordT W64) IntT)
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (Arith And (WordT W64))
                                            [App (Arith (Shift Lsl) (WordT W64))
                                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v3»); Lit (Word64 56w)];
                                                Lit (Word64 32w)]; Lit (Word64 0xFF00000000w)]; Lit (Word64 32w)]]];
                                 Lit (Word8 0w)]; Con (SOME (Short «[]»)) []]]]]);
                 (Pcon (SOME (Short «Badcode»)) [Pvar «v4»],
                  Con (SOME (Short «::»))
                    [Lit (Word8 0w);
                     Con (SOME (Short «::»))
                       [Lit (Word8 0w);
                        Con (SOME (Short «::»))
                          [Lit (Word8 0w); Con (SOME (Short «::»)) [Lit (Word8 0w); Con (SOME (Short «[]»)) []]]]])]]))) -/
def arm8_enc_jumpcmp_equal_imm_v : v :=
  Closure (merge_env arm8Prog_env_20 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (App ListAppend
          [Mat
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
                                                          [Ident («namespace».Short (implode (lit "v7")))],
                                                        Lit (Word8 (n2w 3))],
                                                    Lit (Word8 (n2w 248))]]],
                                        Lit (Word64 (n2w 3))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 5))],
                            Lit (Word64 (n2w 17365880296284618752))]]])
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
                                                            [Ident («namespace».Short (implode (lit "v7")))],
                                                          Lit (Word8 (n2w 3))],
                                                      Lit (Word8 (n2w 248))]]],
                                          Lit (Word64 (n2w 3))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 5))],
                              Lit (Word64 (n2w 17383894694794100736))]]])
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
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Lit (ast.Char (CHR 97)),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "::"))))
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
            Mat
              (If
                (App (ast.Test ast.Equal (WordT W64))
                  [App (ast.Arith ast.Add (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                        Lit (Word64 (n2w 18446744073709551612))],
                    App (ast.Arith ast.Or (WordT W64))
                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith ast.Add (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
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
                                                [Ident («namespace».Short (implode (lit "v6")))],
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
                                              [Ident («namespace».Short (implode (lit "v6")))],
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
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Lit (ast.Char (CHR 105)),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Lit (ast.Char (CHR 116)),
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Lit (ast.Char (CHR 105)),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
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
                                                                                          (implode (lit "::"))))
                                                                                      [Lit (ast.Char (CHR 108)),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]]]]]]]]]]]]]]]]))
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
                                [Lit (Word8 (n2w 0)), Con (some («namespace».Short (implode (lit "[]")))) []]]]])]])))

/- HOL4: arm8Prog_env_21 = write «arm8_enc_jumpcmp_equal_imm» arm8_enc_jumpcmp_equal_imm_v arm8Prog_env_20 -/
def arm8Prog_env_21 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_equal_imm")) arm8_enc_jumpcmp_equal_imm_v arm8Prog_env_20

/- HOL4: arm8_enc_jumpcmp_nottest_reg_v =
  Closure (merge_env arm8Prog_env_21 (merge_env arm7Prog_env_79 init_env)) «v5»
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
def arm8_enc_jumpcmp_nottest_reg_v : v :=
  Closure (merge_env arm8Prog_env_21 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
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

/- HOL4: arm8Prog_env_22 = write «arm8_enc_jumpcmp_nottest_reg» arm8_enc_jumpcmp_nottest_reg_v arm8Prog_env_21 -/
def arm8Prog_env_22 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_nottest_reg")) arm8_enc_jumpcmp_nottest_reg_v arm8Prog_env_21

/- HOL4: arm8_enc_jumpcmp_notless_reg_v =
  Closure (merge_env arm8Prog_env_22 (merge_env arm7Prog_env_79 init_env)) «v5»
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
                                   Lit (Word64 0x5400000A00000000w)]])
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
def arm8_enc_jumpcmp_notless_reg_v : v :=
  Closure (merge_env arm8Prog_env_22 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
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
                                    Lit (Word64 (n2w 6052837942135619584))]])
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

/- HOL4: arm8Prog_env_23 = write «arm8_enc_jumpcmp_notless_reg» arm8_enc_jumpcmp_notless_reg_v arm8Prog_env_22 -/
def arm8Prog_env_23 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_notless_reg")) arm8_enc_jumpcmp_notless_reg_v arm8Prog_env_22

/- HOL4: arm8_enc_jumpcmp_notlower_reg_v =
  Closure (merge_env arm8Prog_env_23 (merge_env arm7Prog_env_79 init_env)) «v5»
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
                                   Lit (Word64 0x5400000200000000w)]])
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
def arm8_enc_jumpcmp_notlower_reg_v : v :=
  Closure (merge_env arm8Prog_env_23 (merge_env arm7Prog_env_79 init_env)) (implode (lit "v5"))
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
                                    Lit (Word64 (n2w 6052837907775881216))]])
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

/- HOL4: arm8Prog_env_24 = write «arm8_enc_jumpcmp_notlower_reg» arm8_enc_jumpcmp_notlower_reg_v arm8Prog_env_23 -/
def arm8Prog_env_24 : sem_env v :=
  write (implode (lit "arm8_enc_jumpcmp_notlower_reg")) arm8_enc_jumpcmp_notlower_reg_v arm8Prog_env_23

end arm8Prog
