import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.Ag32Prog
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Encoders.Ag32.Ag32
import CakeML.Compiler.Encoders.Ag32.Ag32Target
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
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace ag32Prog
open HOL
open ag32 (funcT instruction reg_immT shiftT)
open ag32_target (ag32_config ag32_enc)
open asm (Addr Binop Const Inst JumpCmp Load Load16 Load32 Load8 Loc Mem Store Store16 Store32 Store8 addr asm asm_config binop cmp inst memop reg_imm)
open ast (Andalso App BoolT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar StrLit Test W64 W8 Word64 Word8 WordT exp lop op opb pat prim_type shift test word_size)
open hol_baseProg (hol_baseProg_env_88)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (eval_rel init_env merge_env write write_cons)
open ml_translator (BOOL PAIR_TYPE WORD build_state no_change_refs)
open mlstring (implode mlstring)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Recclosure Refv TypeStamp W8array sem_env stamp state store_v v)

/- HOL4: ag32Prog_env =
  write_cons «Reg» (1,TypeStamp «Reg» 55 1) (write_cons «Imm» (1,TypeStamp «Imm» 55 0) hol_baseProg_env_88) -/
def ag32Prog_env : sem_env v :=
  write_cons (implode (lit "Reg")) (1, TypeStamp (implode (lit "Reg")) 55 1)
    (write_cons (implode (lit "Imm")) (1, TypeStamp (implode (lit "Imm")) 55 0) hol_baseProg_env_88)

/- HOL4: ri2bits_v =
  Closure (merge_env ag32Prog_env init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Imm»)) [Pvar «v1»],
         App (Arith Or (WordT W8))
           [Lit (Word8 128w); App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v1»); Lit (Word8 1w)]]);
        (Pcon (SOME (Short «Reg»)) [Pvar «v2»],App (Arith (Shift Lsr) (WordT W8)) [Var (Short «v2»); Lit (Word8 1w)])]) -/
def ri2bits_v : v :=
  Closure (merge_env ag32Prog_env init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Imm")))) [Pvar (implode (lit "v1"))],
          App (ast.Arith ast.Or (WordT W8))
            [Lit (Word8 (n2w 128)),
              App (ast.Arith (ast.Shift Lsr) (WordT W8))
                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word8 (n2w 1))]]),
        (Pcon (some («namespace».Short (implode (lit "Reg")))) [Pvar (implode (lit "v2"))],
          App (ast.Arith (ast.Shift Lsr) (WordT W8))
            [Ident («namespace».Short (implode (lit "v2"))), Lit (Word8 (n2w 1))])])

/- HOL4: ag32Prog_env_0 = write «ri2bits» ri2bits_v ag32Prog_env -/
def ag32Prog_env_0 : sem_env v := write (implode (lit "ri2bits")) ri2bits_v ag32Prog_env

/- HOL4: ag32Prog_env_1 =
  write_cons «Fsnd» (0,TypeStamp «Fsnd» 56 15)
    (write_cons «Flower» (0,TypeStamp «Flower» 56 14)
       (write_cons «Fless» (0,TypeStamp «Fless» 56 13)
          (write_cons «Fequal» (0,TypeStamp «Fequal» 56 12)
             (write_cons «Fxor» (0,TypeStamp «Fxor» 56 11)
                (write_cons «For» (0,TypeStamp «For» 56 10)
                   (write_cons «Fand» (0,TypeStamp «Fand» 56 9)
                      (write_cons «Fmulhu» (0,TypeStamp «Fmulhu» 56 8)
                         (write_cons «Fmul» (0,TypeStamp «Fmul» 56 7)
                            (write_cons «Fdec» (0,TypeStamp «Fdec» 56 6)
                               (write_cons «Finc» (0,TypeStamp «Finc» 56 5)
                                  (write_cons «Foverflow» (0,TypeStamp «Foverflow» 56 4)
                                     (write_cons «Fcarry» (0,TypeStamp «Fcarry» 56 3)
                                        (write_cons «Fsub» (0,TypeStamp «Fsub» 56 2)
                                           (write_cons «Faddwithcarry» (0,TypeStamp «Faddwithcarry» 56 1)
                                              (write_cons «Fadd» (0,TypeStamp «Fadd» 56 0) ag32Prog_env_0))))))))))))))) -/
def ag32Prog_env_1 : sem_env v :=
  write_cons (implode (lit "Fsnd")) (0, TypeStamp (implode (lit "Fsnd")) 56 15)
    (write_cons (implode (lit "Flower")) (0, TypeStamp (implode (lit "Flower")) 56 14)
      (write_cons (implode (lit "Fless")) (0, TypeStamp (implode (lit "Fless")) 56 13)
        (write_cons (implode (lit "Fequal")) (0, TypeStamp (implode (lit "Fequal")) 56 12)
          (write_cons (implode (lit "Fxor")) (0, TypeStamp (implode (lit "Fxor")) 56 11)
            (write_cons (implode (lit "For")) (0, TypeStamp (implode (lit "For")) 56 10)
              (write_cons (implode (lit "Fand")) (0, TypeStamp (implode (lit "Fand")) 56 9)
                (write_cons (implode (lit "Fmulhu")) (0, TypeStamp (implode (lit "Fmulhu")) 56 8)
                  (write_cons (implode (lit "Fmul")) (0, TypeStamp (implode (lit "Fmul")) 56 7)
                    (write_cons (implode (lit "Fdec")) (0, TypeStamp (implode (lit "Fdec")) 56 6)
                      (write_cons (implode (lit "Finc")) (0, TypeStamp (implode (lit "Finc")) 56 5)
                        (write_cons (implode (lit "Foverflow")) (0, TypeStamp (implode (lit "Foverflow")) 56 4)
                          (write_cons (implode (lit "Fcarry")) (0, TypeStamp (implode (lit "Fcarry")) 56 3)
                            (write_cons (implode (lit "Fsub")) (0, TypeStamp (implode (lit "Fsub")) 56 2)
                              (write_cons (implode (lit "Faddwithcarry"))
                                (0, TypeStamp (implode (lit "Faddwithcarry")) 56 1)
                                (write_cons (implode (lit "Fadd")) (0, TypeStamp (implode (lit "Fadd")) 56 0)
                                  ag32Prog_env_0)))))))))))))))

/- HOL4: funct2num_v =
  Closure (merge_env ag32Prog_env_1 init_env) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Fadd»)) [],Lit (IntLit 0)); (Pcon (SOME (Short «Faddwithcarry»)) [],Lit (IntLit 1));
        (Pcon (SOME (Short «Fsub»)) [],Lit (IntLit 2)); (Pcon (SOME (Short «Fcarry»)) [],Lit (IntLit 3));
        (Pcon (SOME (Short «Foverflow»)) [],Lit (IntLit 4)); (Pcon (SOME (Short «Finc»)) [],Lit (IntLit 5));
        (Pcon (SOME (Short «Fdec»)) [],Lit (IntLit 6)); (Pcon (SOME (Short «Fmul»)) [],Lit (IntLit 7));
        (Pcon (SOME (Short «Fmulhu»)) [],Lit (IntLit 8)); (Pcon (SOME (Short «Fand»)) [],Lit (IntLit 9));
        (Pcon (SOME (Short «For»)) [],Lit (IntLit 10)); (Pcon (SOME (Short «Fxor»)) [],Lit (IntLit 11));
        (Pcon (SOME (Short «Fequal»)) [],Lit (IntLit 12)); (Pcon (SOME (Short «Fless»)) [],Lit (IntLit 13));
        (Pcon (SOME (Short «Flower»)) [],Lit (IntLit 14)); (Pcon (SOME (Short «Fsnd»)) [],Lit (IntLit 15))]) -/
def funct2num_v : v :=
  Closure (merge_env ag32Prog_env_1 init_env) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Fadd")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Faddwithcarry")))) [], Lit (IntLit (int_of_num 1))),
        (Pcon (some («namespace».Short (implode (lit "Fsub")))) [], Lit (IntLit (int_of_num 2))),
        (Pcon (some («namespace».Short (implode (lit "Fcarry")))) [], Lit (IntLit (int_of_num 3))),
        (Pcon (some («namespace».Short (implode (lit "Foverflow")))) [], Lit (IntLit (int_of_num 4))),
        (Pcon (some («namespace».Short (implode (lit "Finc")))) [], Lit (IntLit (int_of_num 5))),
        (Pcon (some («namespace».Short (implode (lit "Fdec")))) [], Lit (IntLit (int_of_num 6))),
        (Pcon (some («namespace».Short (implode (lit "Fmul")))) [], Lit (IntLit (int_of_num 7))),
        (Pcon (some («namespace».Short (implode (lit "Fmulhu")))) [], Lit (IntLit (int_of_num 8))),
        (Pcon (some («namespace».Short (implode (lit "Fand")))) [], Lit (IntLit (int_of_num 9))),
        (Pcon (some («namespace».Short (implode (lit "For")))) [], Lit (IntLit (int_of_num 10))),
        (Pcon (some («namespace».Short (implode (lit "Fxor")))) [], Lit (IntLit (int_of_num 11))),
        (Pcon (some («namespace».Short (implode (lit "Fequal")))) [], Lit (IntLit (int_of_num 12))),
        (Pcon (some («namespace».Short (implode (lit "Fless")))) [], Lit (IntLit (int_of_num 13))),
        (Pcon (some («namespace».Short (implode (lit "Flower")))) [], Lit (IntLit (int_of_num 14))),
        (Pcon (some («namespace».Short (implode (lit "Fsnd")))) [], Lit (IntLit (int_of_num 15)))])

/- HOL4: ag32Prog_env_2 = write «funct2num» funct2num_v ag32Prog_env_1 -/
def ag32Prog_env_2 : sem_env v := write (implode (lit "funct2num")) funct2num_v ag32Prog_env_1

/- HOL4: ag32Prog_env_3 =
  write_cons «Shiftror» (0,TypeStamp «Shiftror» 57 3)
    (write_cons «Shiftar» (0,TypeStamp «Shiftar» 57 2)
       (write_cons «Shiftlr» (0,TypeStamp «Shiftlr» 57 1)
          (write_cons «Shiftll» (0,TypeStamp «Shiftll» 57 0) ag32Prog_env_2))) -/
def ag32Prog_env_3 : sem_env v :=
  write_cons (implode (lit "Shiftror")) (0, TypeStamp (implode (lit "Shiftror")) 57 3)
    (write_cons (implode (lit "Shiftar")) (0, TypeStamp (implode (lit "Shiftar")) 57 2)
      (write_cons (implode (lit "Shiftlr")) (0, TypeStamp (implode (lit "Shiftlr")) 57 1)
        (write_cons (implode (lit "Shiftll")) (0, TypeStamp (implode (lit "Shiftll")) 57 0) ag32Prog_env_2)))

/- HOL4: shiftt2num_v =
  Closure (merge_env ag32Prog_env_3 init_env) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Shiftll»)) [],Lit (IntLit 0)); (Pcon (SOME (Short «Shiftlr»)) [],Lit (IntLit 1));
        (Pcon (SOME (Short «Shiftar»)) [],Lit (IntLit 2)); (Pcon (SOME (Short «Shiftror»)) [],Lit (IntLit 3))]) -/
def shiftt2num_v : v :=
  Closure (merge_env ag32Prog_env_3 init_env) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Shiftll")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Shiftlr")))) [], Lit (IntLit (int_of_num 1))),
        (Pcon (some («namespace».Short (implode (lit "Shiftar")))) [], Lit (IntLit (int_of_num 2))),
        (Pcon (some («namespace».Short (implode (lit "Shiftror")))) [], Lit (IntLit (int_of_num 3)))])

/- HOL4: ag32Prog_env_4 = write «shiftt2num» shiftt2num_v ag32Prog_env_3 -/
def ag32Prog_env_4 : sem_env v := write (implode (lit "shiftt2num")) shiftt2num_v ag32Prog_env_3

/- HOL4: enc_v =
  Closure (merge_env ag32Prog_env_4 init_env) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon NONE [Pvar «v8»; Pvar «v7»],
         Mat (Var (Short «v7»))
           [(Pcon NONE [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v5»))
               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App (Arith Or (WordT W64))
                       [App (Arith (Shift Lsl) (WordT W64))
                          [App (Arith (Shift Lsl) (WordT W64))
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                   [App (FromTo (WordT W8) IntT) [App Opapp [Var (Short «ri2bits»); Var (Short «v6»)]]];
                                 Lit (Word64 1w)]; Lit (Word64 32w)]; Lit (Word64 25w)];
                        App (Arith Or (WordT W64))
                          [App (Arith (Shift Lsl) (WordT W64))
                             [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (FromTo IntT (WordT W64))
                                      [App (FromTo (WordT W8) IntT)
                                         [App Opapp [Var (Short «ri2bits»); Var (Short «v4»)]]]; Lit (Word64 1w)];
                                 Lit (Word64 32w)]; Lit (Word64 17w)];
                           App (Arith Or (WordT W64))
                             [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (FromTo (WordT W8) IntT)
                                            [App Opapp [Var (Short «ri2bits»); Var (Short «v2»)]]]; Lit (Word64 1w)];
                                    Lit (Word64 32w)]; Lit (Word64 10w)];
                              App (Arith Or (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (FromTo IntT (WordT W64))
                                            [App (FromTo (WordT W8) IntT)
                                               [App (Arith (Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                     [App Opapp [Var (Short «funct2num»); Var (Short «v8»)]];
                                                   Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                    Lit (Word64 6w)];
                                 App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v1»)]];
                                       Lit (Word64 2w)]; Lit (Word64 32w)]]]]])])])])]) -/
def enc_v : v :=
  Closure (merge_env ag32Prog_env_4 init_env) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "ri2bits"))),
                                                        Ident («namespace».Short (implode (lit "v6")))]]],
                                            Lit (Word64 (n2w 1))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 25))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "ri2bits"))),
                                                            Ident («namespace».Short (implode (lit "v4")))]]],
                                                Lit (Word64 (n2w 1))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 17))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "ri2bits"))),
                                                                Ident («namespace».Short (implode (lit "v2")))]]],
                                                    Lit (Word64 (n2w 1))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 10))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "funct2num"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v8")))]],
                                                                    Lit (Word8 (n2w 4))]]],
                                                        Lit (Word64 (n2w 4))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 6))],
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [Ident («namespace».Short (implode (lit "v1")))]],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 32))]]]]])])])])])

/- HOL4: ag32Prog_env_5 = write «enc» enc_v ag32Prog_env_4 -/
def ag32Prog_env_5 : sem_env v := write (implode (lit "enc")) enc_v ag32Prog_env_4

/- HOL4: encshift_v =
  Closure (merge_env ag32Prog_env_5 init_env) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon NONE [Pvar «v8»; Pvar «v7»],
         Mat (Var (Short «v7»))
           [(Pcon NONE [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v5»))
               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App (Arith Or (WordT W64))
                       [App (Arith (Shift Lsl) (WordT W64))
                          [App (Arith (Shift Lsl) (WordT W64))
                             [App (Arith (Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                   [App (FromTo (WordT W8) IntT) [App Opapp [Var (Short «ri2bits»); Var (Short «v6»)]]];
                                 Lit (Word64 1w)]; Lit (Word64 32w)]; Lit (Word64 25w)];
                        App (Arith Or (WordT W64))
                          [App (Arith (Shift Lsl) (WordT W64))
                             [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsr) (WordT W64))
                                   [App (FromTo IntT (WordT W64))
                                      [App (FromTo (WordT W8) IntT)
                                         [App Opapp [Var (Short «ri2bits»); Var (Short «v4»)]]]; Lit (Word64 1w)];
                                 Lit (Word64 32w)]; Lit (Word64 17w)];
                           App (Arith Or (WordT W64))
                             [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                         [App (FromTo (WordT W8) IntT)
                                            [App Opapp [Var (Short «ri2bits»); Var (Short «v2»)]]]; Lit (Word64 1w)];
                                    Lit (Word64 32w)]; Lit (Word64 10w)];
                              App (Arith Or (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsl) (WordT W64))
                                      [App (Arith (Shift Lsr) (WordT W64))
                                         [App (FromTo IntT (WordT W64))
                                            [App (FromTo (WordT W8) IntT)
                                               [App (Arith (Shift Lsl) (WordT W8))
                                                  [App (FromTo IntT (WordT W8))
                                                     [App Opapp [Var (Short «shiftt2num»); Var (Short «v8»)]];
                                                   Lit (Word8 4w)]]]; Lit (Word64 4w)]; Lit (Word64 32w)];
                                    Lit (Word64 6w)];
                                 App (Arith (Shift Lsl) (WordT W64))
                                   [App (Arith (Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v1»)]];
                                       Lit (Word64 2w)]; Lit (Word64 32w)]]]]])])])])]) -/
def encshift_v : v :=
  Closure (merge_env ag32Prog_env_5 init_env) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "ri2bits"))),
                                                        Ident («namespace».Short (implode (lit "v6")))]]],
                                            Lit (Word64 (n2w 1))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 25))],
                                App (ast.Arith ast.Or (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [App (FromTo (WordT W8) IntT)
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "ri2bits"))),
                                                            Ident («namespace».Short (implode (lit "v4")))]]],
                                                Lit (Word64 (n2w 1))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 17))],
                                    App (ast.Arith ast.Or (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "ri2bits"))),
                                                                Ident («namespace».Short (implode (lit "v2")))]]],
                                                    Lit (Word64 (n2w 1))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 10))],
                                        App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [App (FromTo (WordT W8) IntT)
                                                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                                  [App (FromTo IntT (WordT W8))
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "shiftt2num"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v8")))]],
                                                                    Lit (Word8 (n2w 4))]]],
                                                        Lit (Word64 (n2w 4))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 6))],
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (FromTo IntT (WordT W64))
                                                      [App (FromTo (WordT W8) IntT)
                                                          [Ident («namespace».Short (implode (lit "v1")))]],
                                                    Lit (Word64 (n2w 2))],
                                                Lit (Word64 (n2w 32))]]]]])])])])])

/- HOL4: ag32Prog_env_6 = write «encshift» encshift_v ag32Prog_env_5 -/
def ag32Prog_env_6 : sem_env v := write (implode (lit "encshift")) encshift_v ag32Prog_env_5

/- HOL4: ag32Prog_env_7 =
  write_cons «Storemembyte» (1,TypeStamp «Storemembyte» 58 15)
    (write_cons «Storemem» (1,TypeStamp «Storemem» 58 14)
       (write_cons «Shift» (1,TypeStamp «Shift» 58 13)
          (write_cons «Reservedinstr» (0,TypeStamp «Reservedinstr» 58 12)
             (write_cons «Out» (1,TypeStamp «Out» 58 11)
                (write_cons «Normal» (1,TypeStamp «Normal» 58 10)
                   (write_cons «Loadupperconstant» (1,TypeStamp «Loadupperconstant» 58 9)
                      (write_cons «Loadmembyte» (1,TypeStamp «Loadmembyte» 58 8)
                         (write_cons «Loadmem» (1,TypeStamp «Loadmem» 58 7)
                            (write_cons «Loadconstant» (1,TypeStamp «Loadconstant» 58 6)
                               (write_cons «Jumpifzero» (1,TypeStamp «Jumpifzero» 58 5)
                                  (write_cons «Jumpifnotzero» (1,TypeStamp «Jumpifnotzero» 58 4)
                                     (write_cons «Jump» (1,TypeStamp «Jump» 58 3)
                                        (write_cons «Interrupt_1» (0,TypeStamp «Interrupt_1» 58 2)
                                           (write_cons «In» (1,TypeStamp «In» 58 1)
                                              (write_cons «Accelerator» (1,TypeStamp «Accelerator» 58 0)
                                                 ag32Prog_env_6))))))))))))))) -/
def ag32Prog_env_7 : sem_env v :=
  write_cons (implode (lit "Storemembyte")) (1, TypeStamp (implode (lit "Storemembyte")) 58 15)
    (write_cons (implode (lit "Storemem")) (1, TypeStamp (implode (lit "Storemem")) 58 14)
      (write_cons (implode (lit "Shift")) (1, TypeStamp (implode (lit "Shift")) 58 13)
        (write_cons (implode (lit "Reservedinstr")) (0, TypeStamp (implode (lit "Reservedinstr")) 58 12)
          (write_cons (implode (lit "Out")) (1, TypeStamp (implode (lit "Out")) 58 11)
            (write_cons (implode (lit "Normal")) (1, TypeStamp (implode (lit "Normal")) 58 10)
              (write_cons (implode (lit "Loadupperconstant")) (1, TypeStamp (implode (lit "Loadupperconstant")) 58 9)
                (write_cons (implode (lit "Loadmembyte")) (1, TypeStamp (implode (lit "Loadmembyte")) 58 8)
                  (write_cons (implode (lit "Loadmem")) (1, TypeStamp (implode (lit "Loadmem")) 58 7)
                    (write_cons (implode (lit "Loadconstant")) (1, TypeStamp (implode (lit "Loadconstant")) 58 6)
                      (write_cons (implode (lit "Jumpifzero")) (1, TypeStamp (implode (lit "Jumpifzero")) 58 5)
                        (write_cons (implode (lit "Jumpifnotzero")) (1, TypeStamp (implode (lit "Jumpifnotzero")) 58 4)
                          (write_cons (implode (lit "Jump")) (1, TypeStamp (implode (lit "Jump")) 58 3)
                            (write_cons (implode (lit "Interrupt_1")) (0, TypeStamp (implode (lit "Interrupt_1")) 58 2)
                              (write_cons (implode (lit "In")) (1, TypeStamp (implode (lit "In")) 58 1)
                                (write_cons (implode (lit "Accelerator"))
                                  (1, TypeStamp (implode (lit "Accelerator")) 58 0) ag32Prog_env_6)))))))))))))))

/- HOL4: encode_v =
  Closure (merge_env ag32Prog_env_7 init_env) «v65»
    (Mat (Var (Short «v65»))
       [(Pcon (SOME (Short «Accelerator»)) [Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
             App Opapp
               [Var (Short «enc»);
                Con NONE
                  [Con (SOME (Short «Fadd»)) [];
                   Con NONE
                     [Con (SOME (Short «Reg»)) [Var (Short «v2»)];
                      Con NONE [Var (Short «v1»); Con NONE [Con (SOME (Short «Imm»)) [Lit (Word8 0w)]; Lit (Word8 32w)]]]]])]);
        (Pcon (SOME (Short «In»)) [Pvar «v4»],
         App Opapp
           [Var (Short «enc»);
            Con NONE
              [Con (SOME (Short «Fadd»)) [];
               Con NONE
                 [Con (SOME (Short «Reg»)) [Var (Short «v4»)];
                  Con NONE
                    [Con (SOME (Short «Imm»)) [Lit (Word8 0w)];
                     Con NONE [Con (SOME (Short «Imm»)) [Lit (Word8 0w)]; Lit (Word8 28w)]]]]]);
        (Pcon (SOME (Short «Interrupt_1»)) [],
         App Opapp
           [Var (Short «enc»);
            Con NONE
              [Con (SOME (Short «Fadd»)) [];
               Con NONE
                 [Con (SOME (Short «Imm»)) [Lit (Word8 0w)];
                  Con NONE
                    [Con (SOME (Short «Imm»)) [Lit (Word8 0w)];
                     Con NONE [Con (SOME (Short «Imm»)) [Lit (Word8 0w)]; Lit (Word8 48w)]]]]]);
        (Pcon (SOME (Short «Jump»)) [Pvar «v9»],
         Mat (Var (Short «v9»))
           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
             Mat (Var (Short «v7»))
               [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                 App Opapp
                   [Var (Short «enc»);
                    Con NONE
                      [Var (Short «v8»);
                       Con NONE
                         [Con (SOME (Short «Reg»)) [Var (Short «v6»)];
                          Con NONE
                            [Var (Short «v5»); Con NONE [Con (SOME (Short «Imm»)) [Lit (Word8 0w)]; Lit (Word8 36w)]]]]])])]);
        (Pcon (SOME (Short «Jumpifnotzero»)) [Pvar «v16»],
         Mat (Var (Short «v16»))
           [(Pcon NONE [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v14»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Mat (Var (Short «v12»))
                   [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                     App Opapp
                       [Var (Short «enc»);
                        Con NONE
                          [Var (Short «v15»);
                           Con NONE
                             [Var (Short «v13»);
                              Con NONE [Var (Short «v11»); Con NONE [Var (Short «v10»); Lit (Word8 44w)]]]]])])])]);
        (Pcon (SOME (Short «Jumpifzero»)) [Pvar «v23»],
         Mat (Var (Short «v23»))
           [(Pcon NONE [Pvar «v22»; Pvar «v21»],
             Mat (Var (Short «v21»))
               [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                 Mat (Var (Short «v19»))
                   [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                     App Opapp
                       [Var (Short «enc»);
                        Con NONE
                          [Var (Short «v22»);
                           Con NONE
                             [Var (Short «v20»);
                              Con NONE [Var (Short «v18»); Con NONE [Var (Short «v17»); Lit (Word8 40w)]]]]])])])]);
        (Pcon (SOME (Short «Loadconstant»)) [Pvar «v28»],
         Mat (Var (Short «v28»))
           [(Pcon NONE [Pvar «v27»; Pvar «v26»],
             Mat (Var (Short «v26»))
               [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                 App (Arith (Shift Lsr) (WordT W64))
                   [App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith Or (WordT W64))
                                                 [App (Arith (Shift Lsr) (WordT W64))
                                                    [Var (Short «v24»); Lit (Word64 1w)];
                                                  App (Arith (Shift Lsl) (WordT W64))
                                                    [App (Arith (Shift Lsl) (WordT W64))
                                                       [App (Arith (Shift Lsr) (WordT W64))
                                                          [App (FromTo IntT (WordT W64))
                                                             [App (FromTo (WordT W8) IntT)
                                                                [If (Var (Short «v25»)) (Lit (Word8 128w))
                                                                   (Lit (Word8 0w))]]; Lit (Word64 7w)];
                                                        Lit (Word64 40w)]; Lit (Word64 23w)]]; Lit (Word64 0w)];
                                            Lit (Word64 1w)]; Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   Lit (Word64 6w)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                           [App (FromTo (WordT W8) IntT) [Var (Short «v27»)]]; Lit (Word64 2w)];
                                      Lit (Word64 33w)]; Lit (Word64 25w)]]; Lit (Word64 0w)]; Lit (Word64 1w)];
                       Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])])]);
        (Pcon (SOME (Short «Loadmem»)) [Pvar «v31»],
         Mat (Var (Short «v31»))
           [(Pcon NONE [Pvar «v30»; Pvar «v29»],
             App Opapp
               [Var (Short «enc»);
                Con NONE
                  [Con (SOME (Short «Fadd»)) [];
                   Con NONE
                     [Con (SOME (Short «Reg»)) [Var (Short «v30»)];
                      Con NONE
                        [Var (Short «v29»); Con NONE [Con (SOME (Short «Imm»)) [Lit (Word8 0w)]; Lit (Word8 16w)]]]]])]);
        (Pcon (SOME (Short «Loadmembyte»)) [Pvar «v34»],
         Mat (Var (Short «v34»))
           [(Pcon NONE [Pvar «v33»; Pvar «v32»],
             App Opapp
               [Var (Short «enc»);
                Con NONE
                  [Con (SOME (Short «Fadd»)) [];
                   Con NONE
                     [Con (SOME (Short «Reg»)) [Var (Short «v33»)];
                      Con NONE
                        [Var (Short «v32»); Con NONE [Con (SOME (Short «Imm»)) [Lit (Word8 0w)]; Lit (Word8 20w)]]]]])]);
        (Pcon (SOME (Short «Loadupperconstant»)) [Pvar «v37»],
         Mat (Var (Short «v37»))
           [(Pcon NONE [Pvar «v36»; Pvar «v35»],
             App (Arith (Shift Lsr) (WordT W64))
               [App (Arith (Shift Lsr) (WordT W64))
                  [App (Arith (Shift Lsr) (WordT W64))
                     [App (Arith Or (WordT W64))
                        [App (Arith (Shift Lsr) (WordT W64))
                           [App (Arith (Shift Lsr) (WordT W64))
                              [App (Arith Or (WordT W64))
                                 [App (Arith (Shift Lsr) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64))
                                       [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v35»); Lit (Word64 15w)];
                                        Lit (Word64 0w)]; Lit (Word64 1w)]; Lit (Word64 0x8000000000000000w)];
                               Lit (Word64 0w)]; Lit (Word64 6w)];
                         App (Arith (Shift Lsl) (WordT W64))
                           [App (Arith (Shift Lsl) (WordT W64))
                              [App (Arith (Shift Lsr) (WordT W64))
                                 [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v36»)]];
                                  Lit (Word64 2w)]; Lit (Word64 33w)]; Lit (Word64 25w)]]; Lit (Word64 0w)];
                   Lit (Word64 1w)]; Lit (Word64 0w)])]);
        (Pcon (SOME (Short «Normal»)) [Pvar «v44»],
         Mat (Var (Short «v44»))
           [(Pcon NONE [Pvar «v43»; Pvar «v42»],
             Mat (Var (Short «v42»))
               [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                 Mat (Var (Short «v40»))
                   [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                     App Opapp
                       [Var (Short «enc»);
                        Con NONE
                          [Var (Short «v43»);
                           Con NONE
                             [Con (SOME (Short «Reg»)) [Var (Short «v41»)];
                              Con NONE [Var (Short «v39»); Con NONE [Var (Short «v38»); Lit (Word8 0w)]]]]])])])]);
        (Pcon (SOME (Short «Out»)) [Pvar «v51»],
         Mat (Var (Short «v51»))
           [(Pcon NONE [Pvar «v50»; Pvar «v49»],
             Mat (Var (Short «v49»))
               [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                 Mat (Var (Short «v47»))
                   [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                     App Opapp
                       [Var (Short «enc»);
                        Con NONE
                          [Var (Short «v50»);
                           Con NONE
                             [Con (SOME (Short «Reg»)) [Var (Short «v48»)];
                              Con NONE [Var (Short «v46»); Con NONE [Var (Short «v45»); Lit (Word8 24w)]]]]])])])]);
        (Pcon (SOME (Short «Reservedinstr»)) [],Lit (Word64 0x3F00000000w));
        (Pcon (SOME (Short «Shift»)) [Pvar «v58»],
         Mat (Var (Short «v58»))
           [(Pcon NONE [Pvar «v57»; Pvar «v56»],
             Mat (Var (Short «v56»))
               [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                 Mat (Var (Short «v54»))
                   [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                     App Opapp
                       [Var (Short «encshift»);
                        Con NONE
                          [Var (Short «v57»);
                           Con NONE
                             [Con (SOME (Short «Reg»)) [Var (Short «v55»)];
                              Con NONE [Var (Short «v53»); Con NONE [Var (Short «v52»); Lit (Word8 4w)]]]]])])])]);
        (Pcon (SOME (Short «Storemem»)) [Pvar «v61»],
         Mat (Var (Short «v61»))
           [(Pcon NONE [Pvar «v60»; Pvar «v59»],
             App Opapp
               [Var (Short «enc»);
                Con NONE
                  [Con (SOME (Short «Fadd»)) [];
                   Con NONE
                     [Con (SOME (Short «Reg»)) [Lit (Word8 0w)];
                      Con NONE [Var (Short «v60»); Con NONE [Var (Short «v59»); Lit (Word8 8w)]]]]])]);
        (Pcon (SOME (Short «Storemembyte»)) [Pvar «v64»],
         Mat (Var (Short «v64»))
           [(Pcon NONE [Pvar «v63»; Pvar «v62»],
             App Opapp
               [Var (Short «enc»);
                Con NONE
                  [Con (SOME (Short «Fadd»)) [];
                   Con NONE
                     [Con (SOME (Short «Reg»)) [Lit (Word8 0w)];
                      Con NONE [Var (Short «v63»); Con NONE [Var (Short «v62»); Lit (Word8 12w)]]]]])])]) -/
def encode_v : v :=
  Closure (merge_env ag32Prog_env_7 init_env) (implode (lit "v65"))
    (Mat (Ident («namespace».Short (implode (lit "v65"))))
      [(Pcon (some («namespace».Short (implode (lit "Accelerator")))) [Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "enc"))),
                    Con none
                      [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Reg"))))
                              [Ident («namespace».Short (implode (lit "v2")))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                                    Lit (Word8 (n2w 32))]]]]])]),
        (Pcon (some («namespace».Short (implode (lit "In")))) [Pvar (implode (lit "v4"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "enc"))),
              Con none
                [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Reg"))))
                        [Ident («namespace».Short (implode (lit "v4")))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 28))]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Interrupt_1")))) [],
          App Opapp
            [Ident («namespace».Short (implode (lit "enc"))),
              Con none
                [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                              Lit (Word8 (n2w 48))]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Jump")))) [Pvar (implode (lit "v9"))],
          Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "enc"))),
                          Con none
                            [Ident («namespace».Short (implode (lit "v8"))),
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [Ident («namespace».Short (implode (lit "v6")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                                          Lit (Word8 (n2w 36))]]]]])])]),
        (Pcon (some («namespace».Short (implode (lit "Jumpifnotzero")))) [Pvar (implode (lit "v16"))],
          Mat (Ident («namespace».Short (implode (lit "v16"))))
            [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v14"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Mat (Ident («namespace».Short (implode (lit "v12"))))
                        [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "enc"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v15"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v13"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v11"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Lit (Word8 (n2w 44))]]]]])])])]),
        (Pcon (some («namespace».Short (implode (lit "Jumpifzero")))) [Pvar (implode (lit "v23"))],
          Mat (Ident («namespace».Short (implode (lit "v23"))))
            [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                Mat (Ident («namespace».Short (implode (lit "v21"))))
                  [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      Mat (Ident («namespace».Short (implode (lit "v19"))))
                        [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "enc"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v22"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v20"))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v18"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v17"))),
                                                Lit (Word8 (n2w 40))]]]]])])])]),
        (Pcon (some («namespace».Short (implode (lit "Loadconstant")))) [Pvar (implode (lit "v28"))],
          Mat (Ident («namespace».Short (implode (lit "v28"))))
            [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                      App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.Or (WordT W64))
                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Or (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [App (ast.Arith ast.Or (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                            [App (ast.Arith ast.Or (WordT W64))
                                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                    [Ident («namespace».Short (implode (lit "v24"))),
                                                                      Lit (Word64 (n2w 1))],
                                                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                            [App (FromTo IntT (WordT W64))
                                                                                [App (FromTo (WordT W8) IntT)
                                                                                    [If
                                                                                        (Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v25"))))
                                                                                        (Lit (Word8 (n2w 128)))
                                                                                        (Lit (Word8 (n2w 0)))]],
                                                                              Lit (Word64 (n2w 7))],
                                                                          Lit (Word64 (n2w 40))],
                                                                      Lit (Word64 (n2w 23))]],
                                                              Lit (Word64 (n2w 0))],
                                                          Lit (Word64 (n2w 1))],
                                                      Lit (Word64 (n2w 9223372036854775808))],
                                                  Lit (Word64 (n2w 0))],
                                              Lit (Word64 (n2w 6))],
                                          App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (FromTo IntT (WordT W64))
                                                        [App (FromTo (WordT W8) IntT)
                                                            [Ident («namespace».Short (implode (lit "v27")))]],
                                                      Lit (Word64 (n2w 2))],
                                                  Lit (Word64 (n2w 33))],
                                              Lit (Word64 (n2w 25))]],
                                      Lit (Word64 (n2w 0))],
                                  Lit (Word64 (n2w 1))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))])])]),
        (Pcon (some («namespace».Short (implode (lit "Loadmem")))) [Pvar (implode (lit "v31"))],
          Mat (Ident («namespace».Short (implode (lit "v31"))))
            [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "enc"))),
                    Con none
                      [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Reg"))))
                              [Ident («namespace».Short (implode (lit "v30")))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v29"))),
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                                    Lit (Word8 (n2w 16))]]]]])]),
        (Pcon (some («namespace».Short (implode (lit "Loadmembyte")))) [Pvar (implode (lit "v34"))],
          Mat (Ident («namespace».Short (implode (lit "v34"))))
            [(Pcon none [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "enc"))),
                    Con none
                      [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Reg"))))
                              [Ident («namespace».Short (implode (lit "v33")))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v32"))),
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))],
                                    Lit (Word8 (n2w 20))]]]]])]),
        (Pcon (some («namespace».Short (implode (lit "Loadupperconstant")))) [Pvar (implode (lit "v37"))],
          Mat (Ident («namespace».Short (implode (lit "v37"))))
            [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                App (ast.Arith (ast.Shift Lsr) (WordT W64))
                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                          [App (ast.Arith ast.Or (WordT W64))
                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.Or (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                      [Ident («namespace».Short (implode (lit "v35"))),
                                                        Lit (Word64 (n2w 15))],
                                                    Lit (Word64 (n2w 0))],
                                                Lit (Word64 (n2w 1))],
                                            Lit (Word64 (n2w 9223372036854775808))],
                                        Lit (Word64 (n2w 0))],
                                    Lit (Word64 (n2w 6))],
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT)
                                                  [Ident («namespace».Short (implode (lit "v36")))]],
                                            Lit (Word64 (n2w 2))],
                                        Lit (Word64 (n2w 33))],
                                    Lit (Word64 (n2w 25))]],
                            Lit (Word64 (n2w 0))],
                        Lit (Word64 (n2w 1))],
                    Lit (Word64 (n2w 0))])]),
        (Pcon (some («namespace».Short (implode (lit "Normal")))) [Pvar (implode (lit "v44"))],
          Mat (Ident («namespace».Short (implode (lit "v44"))))
            [(Pcon none [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                Mat (Ident («namespace».Short (implode (lit "v42"))))
                  [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                      Mat (Ident («namespace».Short (implode (lit "v40"))))
                        [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "enc"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v43"))),
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Reg"))))
                                          [Ident («namespace».Short (implode (lit "v41")))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v39"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v38"))),
                                                Lit (Word8 (n2w 0))]]]]])])])]),
        (Pcon (some («namespace».Short (implode (lit "Out")))) [Pvar (implode (lit "v51"))],
          Mat (Ident («namespace».Short (implode (lit "v51"))))
            [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                Mat (Ident («namespace».Short (implode (lit "v49"))))
                  [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                      Mat (Ident («namespace».Short (implode (lit "v47"))))
                        [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "enc"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v50"))),
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Reg"))))
                                          [Ident («namespace».Short (implode (lit "v48")))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v46"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v45"))),
                                                Lit (Word8 (n2w 24))]]]]])])])]),
        (Pcon (some («namespace».Short (implode (lit "Reservedinstr")))) [], Lit (Word64 (n2w 270582939648))),
        (Pcon (some («namespace».Short (implode (lit "Shift")))) [Pvar (implode (lit "v58"))],
          Mat (Ident («namespace».Short (implode (lit "v58"))))
            [(Pcon none [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                Mat (Ident («namespace».Short (implode (lit "v56"))))
                  [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                      Mat (Ident («namespace».Short (implode (lit "v54"))))
                        [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "encshift"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v57"))),
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Reg"))))
                                          [Ident («namespace».Short (implode (lit "v55")))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v53"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v52"))),
                                                Lit (Word8 (n2w 4))]]]]])])])]),
        (Pcon (some («namespace».Short (implode (lit "Storemem")))) [Pvar (implode (lit "v61"))],
          Mat (Ident («namespace».Short (implode (lit "v61"))))
            [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "enc"))),
                    Con none
                      [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 0))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v60"))),
                                Con none [Ident («namespace».Short (implode (lit "v59"))), Lit (Word8 (n2w 8))]]]]])]),
        (Pcon (some («namespace».Short (implode (lit "Storemembyte")))) [Pvar (implode (lit "v64"))],
          Mat (Ident («namespace».Short (implode (lit "v64"))))
            [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "enc"))),
                    Con none
                      [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 0))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v63"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v62"))), Lit (Word8 (n2w 12))]]]]])])])

/- HOL4: ag32Prog_env_8 = write «encode» encode_v ag32Prog_env_7 -/
def ag32Prog_env_8 : sem_env v := write (implode (lit "encode")) encode_v ag32Prog_env_7

/- HOL4: ag32_encode1_v =
  Closure (merge_env ag32Prog_env_8 init_env) «v2»
    (Let (SOME «v1») (App Opapp [Var (Short «encode»); Var (Short «v2»)])
       (Con (SOME (Short «::»))
          [App (Arith (Shift Lsl) (WordT W8))
             [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                   [App (Arith (Shift Lsr) (WordT W64))
                      [App (Arith And (WordT W64)) [Lit (Word64 0xFF00000000w); Var (Short «v1»)]; Lit (Word64 32w)]]];
              Lit (Word8 0w)];
           Con (SOME (Short «::»))
             [App (Arith (Shift Lsl) (WordT W8))
                [App (FromTo IntT (WordT W8))
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64))
                         [App (Arith And (WordT W64))
                            [Lit (Word64 0xFF00000000w);
                             App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 40w)];
                                Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
              Con (SOME (Short «::»))
                [App (Arith (Shift Lsl) (WordT W8))
                   [App (FromTo IntT (WordT W8))
                      [App (FromTo (WordT W64) IntT)
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0xFF00000000w);
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 48w)];
                                   Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                 Con (SOME (Short «::»))
                   [App (Arith (Shift Lsl) (WordT W8))
                      [App (FromTo IntT (WordT W8))
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0xFF00000000w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 56w)];
                                      Lit (Word64 32w)]]; Lit (Word64 32w)]]]; Lit (Word8 0w)];
                    Con (SOME (Short «[]»)) []]]]])) -/
def ag32_encode1_v : v :=
  Closure (merge_env ag32Prog_env_8 init_env) (implode (lit "v2"))
    (Let (some (implode (lit "v1")))
      (App Opapp [Ident («namespace».Short (implode (lit "encode"))), Ident («namespace».Short (implode (lit "v2")))])
      (Con (some («namespace».Short (implode (lit "::"))))
        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
            [App (FromTo IntT (WordT W8))
                [App (FromTo (WordT W64) IntT)
                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 1095216660480)), Ident («namespace».Short (implode (lit "v1")))],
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
                                        [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 40))],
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
                                            [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 48))],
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
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 56))],
                                              Lit (Word64 (n2w 32))]],
                                      Lit (Word64 (n2w 32))]]],
                          Lit (Word8 (n2w 0))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: ag32Prog_env_9 = write «ag32_encode1» ag32_encode1_v ag32Prog_env_8 -/
def ag32Prog_env_9 : sem_env v := write (implode (lit "ag32_encode1")) ag32_encode1_v ag32Prog_env_8

/- HOL4: ag32_encode_v =
  Recclosure (merge_env ag32Prog_env_9 init_env)
    [(«ag32_encode»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «ag32_encode1»); Var (Short «v2»)];
             App Opapp [Var (Short «ag32_encode»); Var (Short «v1»)]])])] «ag32_encode» -/
def ag32_encode_v : v :=
  Recclosure (merge_env ag32Prog_env_9 init_env)
    [(implode (lit "ag32_encode"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "ag32_encode"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "ag32_encode"))

/- HOL4: ag32Prog_env_10 = write «ag32_encode» ag32_encode_v ag32Prog_env_9 -/
def ag32Prog_env_10 : sem_env v := write (implode (lit "ag32_encode")) ag32_encode_v ag32Prog_env_9

/- HOL4: ag32Prog_env_11 =
  write_cons «Xor» (0,TypeStamp «Xor» 59 4)
    (write_cons «Or» (0,TypeStamp «Or» 59 3)
       (write_cons «And» (0,TypeStamp «And» 59 2)
          (write_cons «Sub» (0,TypeStamp «Sub» 59 1) (write_cons «Add» (0,TypeStamp «Add» 59 0) ag32Prog_env_10)))) -/
def ag32Prog_env_11 : sem_env v :=
  write_cons (implode (lit "Xor")) (0, TypeStamp (implode (lit "Xor")) 59 4)
    (write_cons (implode (lit "Or")) (0, TypeStamp (implode (lit "Or")) 59 3)
      (write_cons (implode (lit "And")) (0, TypeStamp (implode (lit "And")) 59 2)
        (write_cons (implode (lit "Sub")) (0, TypeStamp (implode (lit "Sub")) 59 1)
          (write_cons (implode (lit "Add")) (0, TypeStamp (implode (lit "Add")) 59 0) ag32Prog_env_10))))

/- HOL4: ag32_bop_v =
  Closure (merge_env ag32Prog_env_11 init_env) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Add»)) [],Con (SOME (Short «Fadd»)) []);
        (Pcon (SOME (Short «Sub»)) [],Con (SOME (Short «Fsub»)) []);
        (Pcon (SOME (Short «And»)) [],Con (SOME (Short «Fand»)) []);
        (Pcon (SOME (Short «Or»)) [],Con (SOME (Short «For»)) []);
        (Pcon (SOME (Short «Xor»)) [],Con (SOME (Short «Fxor»)) [])]) -/
def ag32_bop_v : v :=
  Closure (merge_env ag32Prog_env_11 init_env) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Add")))) [],
          Con (some («namespace».Short (implode (lit "Fadd")))) []),
        (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
          Con (some («namespace».Short (implode (lit "Fsub")))) []),
        (Pcon (some («namespace».Short (implode (lit "And")))) [],
          Con (some («namespace».Short (implode (lit "Fand")))) []),
        (Pcon (some («namespace».Short (implode (lit "Or")))) [],
          Con (some («namespace».Short (implode (lit "For")))) []),
        (Pcon (some («namespace».Short (implode (lit "Xor")))) [],
          Con (some («namespace».Short (implode (lit "Fxor")))) [])])

/- HOL4: ag32Prog_env_12 = write «ag32_bop» ag32_bop_v ag32Prog_env_11 -/
def ag32Prog_env_12 : sem_env v := write (implode (lit "ag32_bop")) ag32_bop_v ag32Prog_env_11

/- HOL4: ag32_sh_v =
  Closure (merge_env ag32Prog_env_12 init_env) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Long «Ast» (Short «Lsl»))) [],Con (SOME (Short «Shiftll»)) []);
        (Pcon (SOME (Long «Ast» (Short «Lsr»))) [],Con (SOME (Short «Shiftlr»)) []);
        (Pcon (SOME (Long «Ast» (Short «Asr»))) [],Con (SOME (Short «Shiftar»)) []);
        (Pcon (SOME (Long «Ast» (Short «Ror»))) [],Con (SOME (Short «Shiftror»)) [])]) -/
def ag32_sh_v : v :=
  Closure (merge_env ag32Prog_env_12 init_env) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [],
          Con (some («namespace».Short (implode (lit "Shiftll")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [],
          Con (some («namespace».Short (implode (lit "Shiftlr")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [],
          Con (some («namespace».Short (implode (lit "Shiftar")))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) [],
          Con (some («namespace».Short (implode (lit "Shiftror")))) [])])

/- HOL4: ag32Prog_env_13 = write «ag32_sh» ag32_sh_v ag32Prog_env_12 -/
def ag32Prog_env_13 : sem_env v := write (implode (lit "ag32_sh")) ag32_sh_v ag32Prog_env_12

/- HOL4: ag32Prog_env_14 =
  write_cons «Nottest» (0,TypeStamp «Nottest» 60 7)
    (write_cons «Notless» (0,TypeStamp «Notless» 60 6)
       (write_cons «Notlower» (0,TypeStamp «Notlower» 60 5)
          (write_cons «Notequal» (0,TypeStamp «Notequal» 60 4)
             (write_cons «Test» (0,TypeStamp «Test» 60 3)
                (write_cons «Less_1» (0,TypeStamp «Less_1» 60 2)
                   (write_cons «Lower» (0,TypeStamp «Lower» 60 1)
                      (write_cons «Equal_1» (0,TypeStamp «Equal_1» 60 0) ag32Prog_env_13))))))) -/
def ag32Prog_env_14 : sem_env v :=
  write_cons (implode (lit "Nottest")) (0, TypeStamp (implode (lit "Nottest")) 60 7)
    (write_cons (implode (lit "Notless")) (0, TypeStamp (implode (lit "Notless")) 60 6)
      (write_cons (implode (lit "Notlower")) (0, TypeStamp (implode (lit "Notlower")) 60 5)
        (write_cons (implode (lit "Notequal")) (0, TypeStamp (implode (lit "Notequal")) 60 4)
          (write_cons (implode (lit "Test")) (0, TypeStamp (implode (lit "Test")) 60 3)
            (write_cons (implode (lit "Less_1")) (0, TypeStamp (implode (lit "Less_1")) 60 2)
              (write_cons (implode (lit "Lower")) (0, TypeStamp (implode (lit "Lower")) 60 1)
                (write_cons (implode (lit "Equal_1")) (0, TypeStamp (implode (lit "Equal_1")) 60 0)
                  ag32Prog_env_13)))))))

/- HOL4: ag32_cmp_v =
  Closure (merge_env ag32Prog_env_14 init_env) «v1»
    (Mat (Var (Short «v1»))
       [(Pcon (SOME (Short «Equal_1»)) [],Con (SOME (Short «Fequal»)) []);
        (Pcon (SOME (Short «Lower»)) [],Con (SOME (Short «Flower»)) []);
        (Pcon (SOME (Short «Less_1»)) [],Con (SOME (Short «Fless»)) []);
        (Pcon (SOME (Short «Test»)) [],Con (SOME (Short «Fand»)) []);
        (Pcon (SOME (Short «Notequal»)) [],Con (SOME (Short «Fequal»)) []);
        (Pcon (SOME (Short «Notlower»)) [],Con (SOME (Short «Flower»)) []);
        (Pcon (SOME (Short «Notless»)) [],Con (SOME (Short «Fless»)) []);
        (Pcon (SOME (Short «Nottest»)) [],Con (SOME (Short «Fand»)) [])]) -/
def ag32_cmp_v : v :=
  Closure (merge_env ag32Prog_env_14 init_env) (implode (lit "v1"))
    (Mat (Ident («namespace».Short (implode (lit "v1"))))
      [(Pcon (some («namespace».Short (implode (lit "Equal_1")))) [],
          Con (some («namespace».Short (implode (lit "Fequal")))) []),
        (Pcon (some («namespace».Short (implode (lit "Lower")))) [],
          Con (some («namespace».Short (implode (lit "Flower")))) []),
        (Pcon (some («namespace».Short (implode (lit "Less_1")))) [],
          Con (some («namespace».Short (implode (lit "Fless")))) []),
        (Pcon (some («namespace».Short (implode (lit "Test")))) [],
          Con (some («namespace».Short (implode (lit "Fand")))) []),
        (Pcon (some («namespace».Short (implode (lit "Notequal")))) [],
          Con (some («namespace».Short (implode (lit "Fequal")))) []),
        (Pcon (some («namespace».Short (implode (lit "Notlower")))) [],
          Con (some («namespace».Short (implode (lit "Flower")))) []),
        (Pcon (some («namespace».Short (implode (lit "Notless")))) [],
          Con (some («namespace».Short (implode (lit "Fless")))) []),
        (Pcon (some («namespace».Short (implode (lit "Nottest")))) [],
          Con (some («namespace».Short (implode (lit "Fand")))) [])])

/- HOL4: ag32Prog_env_15 = write «ag32_cmp» ag32_cmp_v ag32Prog_env_14 -/
def ag32Prog_env_15 : sem_env v := write (implode (lit "ag32_cmp")) ag32_cmp_v ag32Prog_env_14

/- HOL4: ag32_jump_constant_v =
  Closure (merge_env ag32Prog_env_15 init_env) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon NONE [Pvar «v5»; Pvar «v4»],
         Mat (Var (Short «v4»))
           [(Pcon NONE [Pvar «v3»; Pvar «v2»],
             Let (SOME «v1»)
               (If (Var (Short «v2»)) (App (Arith Sub (WordT W64)) [Var (Short «v3»); Lit (Word64 0x800000000w)])
                  (Var (Short «v3»)))
               (Con (SOME (Short «::»))
                  [Con (SOME (Short «Loadconstant»))
                     [Con NONE
                        [Var (Short «v5»);
                         Con NONE
                           [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                            App (Arith (Shift Lsl) (WordT W64))
                              [App (Arith And (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)];
                                     Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)]; Lit (Word64 9w)]]]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Short «Loadupperconstant»))
                        [Con NONE
                           [Var (Short «v5»);
                            App (Arith (Shift Lsl) (WordT W64))
                              [App (Arith And (WordT W64))
                                 [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 55w)];
                                     Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)]; Lit (Word64 23w)]]];
                      Con (SOME (Short «[]»)) []]]))])]) -/
def ag32_jump_constant_v : v :=
  Closure (merge_env ag32Prog_env_15 init_env) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (If (Ident («namespace».Short (implode (lit "v2"))))
                    (App (ast.Arith ast.Sub (WordT W64))
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (Word64 (n2w 34359738368))])
                    (Ident («namespace».Short (implode (lit "v3")))))
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con none
                                [App (Test (Compare Lt) IntT)
                                    [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9))]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 55))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 2194728288256))],
                                      Lit (Word64 (n2w 23))]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]))])])

/- HOL4: ag32Prog_env_16 = write «ag32_jump_constant» ag32_jump_constant_v ag32Prog_env_15 -/
def ag32Prog_env_16 : sem_env v :=
  write (implode (lit "ag32_jump_constant")) ag32_jump_constant_v ag32Prog_env_15

/- HOL4: ag32_enc_const_v =
  Closure (merge_env ag32Prog_env_16 init_env) «v5»
    (Fun «v4»
       (App Opapp
          [Var (Short «ag32_encode»);
           If
             (Log Andalso
                (Log Orelse
                   (Log Andalso
                      (App (Test Equal BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                          App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                      (App (Test (Compare Leq) IntT)
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                Lit (Word64 32w)]];
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]]]))
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                      (App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                             Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                (Log Orelse
                   (Log Andalso
                      (App (Test Equal BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                          App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                      (App (Test (Compare Lt) IntT)
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                Lit (Word64 32w)]];
                          App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                   (Log Andalso
                      (App (Arith Not BoolT)
                         [App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                      (App (Test Equal (WordT W64))
                         [App (Arith And (WordT W64)) [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                          Lit (Word64 0w)]))))
             (Let (SOME «v3»)
                (If
                   (Log Orelse
                      (Log Andalso
                         (App (Test Equal BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                Lit (Word64 0w)];
                             App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                   Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                         (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                             App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                   Lit (Word64 32w)]]]))
                      (Log Andalso
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                Lit (Word64 0w)]])
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                   (Con NONE
                      [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                       App (Arith (Shift Lsl) (WordT W64))
                         [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)]])
                   (Con NONE
                      [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                       App (Arith Sub (WordT W64))
                         [Lit (Word64 0w);
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)]]]))
                (Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Short «Loadconstant»))
                          [Con NONE
                             [App (Arith (Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)];
                              Con NONE
                                [Var (Short «v2»);
                                 App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                        Con (SOME (Short «[]»)) []])]))
             (Con (SOME (Short «::»))
                [Con (SOME (Short «Loadconstant»))
                   [Con NONE
                      [App (Arith (Shift Lsl) (WordT W8))
                         [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)];
                       Con NONE
                         [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                      Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                             Lit (Word64 9w)]]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Loadupperconstant»))
                      [Con NONE
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)];
                          App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                      Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                             Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]])])) -/
def ag32_enc_const_v : v :=
  Closure (merge_env ag32Prog_env_16 init_env) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "ag32_encode"))),
          If
            (Log Andalso
              (Log Orelse
                (Log Andalso
                  (App (Test ast.Equal BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith ast.Sub (WordT W64))
                                [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))],
                      App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test (Compare Leq) IntT)
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith ast.Sub (WordT W64))
                                [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                              Lit (Word64 (n2w 32))]],
                      App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 32))]]]))
                (Log Andalso
                  (App (ast.Arith ast.Not BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith ast.Sub (WordT W64))
                                [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 9223372036854775808))],
                      Lit (Word64 (n2w 0))])))
              (Log Orelse
                (Log Andalso
                  (App (Test ast.Equal BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))],
                      App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test (Compare Lt) IntT)
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 32))]],
                      App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                (Log Andalso
                  (App (ast.Arith ast.Not BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                      Lit (Word64 (n2w 0))]))))
            (Let (some (implode (lit "v3")))
              (If
                (Log Orelse
                  (Log Andalso
                    (App (Test ast.Equal BoolT)
                      [App (Test ast.Equal (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                            Lit (Word64 (n2w 0))],
                        App (Test ast.Equal (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 9223372036854775808))],
                            Lit (Word64 (n2w 0))]])
                    (App (Test (Compare Leq) IntT)
                      [App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64)) [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                        App (FromTo (WordT W64) IntT)
                          [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                    Lit (Word64 (n2w 32))],
                                Lit (Word64 (n2w 32))]]]))
                  (Log Andalso
                    (App (ast.Arith ast.Not BoolT)
                      [App (Test ast.Equal (WordT W64))
                          [App (ast.Arith ast.And (WordT W64))
                              [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                            Lit (Word64 (n2w 0))]])
                    (App (Test ast.Equal (WordT W64))
                      [App (ast.Arith ast.And (WordT W64))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                                Lit (Word64 (n2w 32))],
                            Lit (Word64 (n2w 9223372036854775808))],
                        Lit (Word64 (n2w 0))])))
                (Con none
                  [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                        Lit (Word64 (n2w 32))]])
                (Con none
                  [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                    App (ast.Arith ast.Sub (WordT W64))
                      [Lit (Word64 (n2w 0)),
                        App (ast.Arith (ast.Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v4")))],
                            Lit (Word64 (n2w 32))]]]))
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                    Lit (Word8 (n2w 2))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []])]))
            (Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                  [Con none
                      [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                            Lit (Word8 (n2w 2))],
                        Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v4")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 36028792723996672))],
                                Lit (Word64 (n2w 9))]]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                      [Con none
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                Lit (Word8 (n2w 2))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v4")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 55))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 2194728288256))],
                                Lit (Word64 (n2w 23))]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]])]))

/- HOL4: ag32Prog_env_17 = write «ag32_enc_const» ag32_enc_const_v ag32Prog_env_16 -/
def ag32Prog_env_17 : sem_env v := write (implode (lit "ag32_enc_const")) ag32_enc_const_v ag32Prog_env_16

/- HOL4: ag32_enc_jumpcmp_imm_v =
  Closure (merge_env ag32Prog_env_17 init_env) «v3»
    (Fun «v5»
       (Fun «v4»
          (Fun «v2»
             (Let (SOME «v1»)
                (Con NONE
                   [App Opapp [Var (Short «ag32_cmp»); Var (Short «v3»)];
                    Con NONE
                      [Con (SOME (Short «Reg»)) [Lit (Word8 252w)];
                       Con NONE
                         [Con (SOME (Short «Reg»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                          Con (SOME (Short «Imm»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v4»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]])
                (App Opapp
                   [Var (Short «ag32_encode»);
                    App ListAppend
                      [App Opapp
                         [Var (Short «ag32_jump_constant»);
                          Con NONE
                            [Lit (Word8 252w);
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]];
                       Con (SOME (Short «::»))
                         [If
                            (Log Orelse (App Equality [Var (Short «v3»); Con (SOME (Short «Test»)) []])
                               (Log Orelse (App Equality [Var (Short «v3»); Con (SOME (Short «Notequal»)) []])
                                  (Log Orelse (App Equality [Var (Short «v3»); Con (SOME (Short «Notless»)) []])
                                     (App Equality [Var (Short «v3»); Con (SOME (Short «Notlower»)) []]))))
                            (Con (SOME (Short «Jumpifzero»)) [Var (Short «v1»)])
                            (Con (SOME (Short «Jumpifnotzero»)) [Var (Short «v1»)]); Con (SOME (Short «[]»)) []]]]))))) -/
def ag32_enc_jumpcmp_imm_v : v :=
  Closure (merge_env ag32Prog_env_17 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v2"))
          (Let (some (implode (lit "v1")))
            (Con none
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ag32_cmp"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))],
                    Con none
                      [Con (some («namespace».Short (implode (lit "Reg"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                Lit (Word8 (n2w 2))]],
                        Con (some («namespace».Short (implode (lit "Imm"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8))
                                  [App (FromTo (WordT W64) IntT)
                                      [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v4")))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 32))]]],
                                Lit (Word8 (n2w 2))]]]]])
            (App Opapp
              [Ident («namespace».Short (implode (lit "ag32_encode"))),
                App ListAppend
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ag32_jump_constant"))),
                        Con none
                          [Lit (Word8 (n2w 252)),
                            Con none
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word64 (n2w 32))],
                                App (Test (Compare Leq) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [If
                          (Log Orelse
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Con (some («namespace».Short (implode (lit "Test")))) []])
                            (Log Orelse
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Con (some («namespace».Short (implode (lit "Notequal")))) []])
                              (Log Orelse
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    Con (some («namespace».Short (implode (lit "Notless")))) []])
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    Con (some («namespace».Short (implode (lit "Notlower")))) []]))))
                          (Con (some («namespace».Short (implode (lit "Jumpifzero"))))
                            [Ident («namespace».Short (implode (lit "v1")))])
                          (Con (some («namespace».Short (implode (lit "Jumpifnotzero"))))
                            [Ident («namespace».Short (implode (lit "v1")))]),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])))))

/- HOL4: ag32Prog_env_18 = write «ag32_enc_jumpcmp_imm» ag32_enc_jumpcmp_imm_v ag32Prog_env_17 -/
def ag32Prog_env_18 : sem_env v :=
  write (implode (lit "ag32_enc_jumpcmp_imm")) ag32_enc_jumpcmp_imm_v ag32Prog_env_17

/- HOL4: ag32_enc_jumpcmp_reg_v =
  Closure (merge_env ag32Prog_env_18 init_env) «v3»
    (Fun «v5»
       (Fun «v4»
          (Fun «v2»
             (Let (SOME «v1»)
                (Con NONE
                   [App Opapp [Var (Short «ag32_cmp»); Var (Short «v3»)];
                    Con NONE
                      [Con (SOME (Short «Reg»)) [Lit (Word8 252w)];
                       Con NONE
                         [Con (SOME (Short «Reg»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                          Con (SOME (Short «Reg»))
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]]])
                (App Opapp
                   [Var (Short «ag32_encode»);
                    App ListAppend
                      [App Opapp
                         [Var (Short «ag32_jump_constant»);
                          Con NONE
                            [Lit (Word8 252w);
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
                                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]];
                       Con (SOME (Short «::»))
                         [If
                            (Log Orelse (App Equality [Var (Short «v3»); Con (SOME (Short «Test»)) []])
                               (Log Orelse (App Equality [Var (Short «v3»); Con (SOME (Short «Notequal»)) []])
                                  (Log Orelse (App Equality [Var (Short «v3»); Con (SOME (Short «Notless»)) []])
                                     (App Equality [Var (Short «v3»); Con (SOME (Short «Notlower»)) []]))))
                            (Con (SOME (Short «Jumpifzero»)) [Var (Short «v1»)])
                            (Con (SOME (Short «Jumpifnotzero»)) [Var (Short «v1»)]); Con (SOME (Short «[]»)) []]]]))))) -/
def ag32_enc_jumpcmp_reg_v : v :=
  Closure (merge_env ag32Prog_env_18 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v2"))
          (Let (some (implode (lit "v1")))
            (Con none
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ag32_cmp"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Con none
                  [Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))],
                    Con none
                      [Con (some («namespace».Short (implode (lit "Reg"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                Lit (Word8 (n2w 2))]],
                        Con (some («namespace».Short (implode (lit "Reg"))))
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                Lit (Word8 (n2w 2))]]]]])
            (App Opapp
              [Ident («namespace».Short (implode (lit "ag32_encode"))),
                App ListAppend
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ag32_jump_constant"))),
                        Con none
                          [Lit (Word8 (n2w 252)),
                            Con none
                              [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))],
                                    Lit (Word64 (n2w 32))],
                                App (Test (Compare Leq) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [If
                          (Log Orelse
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Con (some («namespace».Short (implode (lit "Test")))) []])
                            (Log Orelse
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Con (some («namespace».Short (implode (lit "Notequal")))) []])
                              (Log Orelse
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    Con (some («namespace».Short (implode (lit "Notless")))) []])
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    Con (some («namespace».Short (implode (lit "Notlower")))) []]))))
                          (Con (some («namespace».Short (implode (lit "Jumpifzero"))))
                            [Ident («namespace».Short (implode (lit "v1")))])
                          (Con (some («namespace».Short (implode (lit "Jumpifnotzero"))))
                            [Ident («namespace».Short (implode (lit "v1")))]),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])))))

/- HOL4: ag32Prog_env_19 = write «ag32_enc_jumpcmp_reg» ag32_enc_jumpcmp_reg_v ag32Prog_env_18 -/
def ag32Prog_env_19 : sem_env v :=
  write (implode (lit "ag32_enc_jumpcmp_reg")) ag32_enc_jumpcmp_reg_v ag32Prog_env_18

/- HOL4: ag32_enc_loc_v =
  Closure (merge_env ag32Prog_env_19 init_env) «v3»
    (Fun «v2»
       (Let (SOME «v1»)
          (App (Arith Sub (WordT W64))
             [App (Arith (Shift Lsl) (WordT W64)) [App (FromTo IntT (WordT W64)) [Var (Short «v2»)]; Lit (Word64 32w)];
              Lit (Word64 0x400000000w)])
          (App Opapp
             [Var (Short «ag32_encode»);
              Con (SOME (Short «::»))
                [Con (SOME (Short «Jump»))
                   [Con NONE
                      [Con (SOME (Short «Fadd»)) [];
                       Con NONE
                         [App (Arith (Shift Lsl) (WordT W8))
                            [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 2w)];
                          Con (SOME (Short «Imm»)) [Lit (Word8 16w)]]]];
                 App ListAppend
                   [App Opapp
                      [Var (Short «ag32_jump_constant»);
                       Con NONE
                         [Lit (Word8 252w);
                          Con NONE [Var (Short «v1»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]]; Con (SOME (Short «[]»)) []]]]]))) -/
def ag32_enc_loc_v : v :=
  Closure (merge_env ag32Prog_env_19 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Let (some (implode (lit "v1")))
        (App (ast.Arith ast.Sub (WordT W64))
          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))], Lit (Word64 (n2w 32))],
            Lit (Word64 (n2w 17179869184))])
        (App Opapp
          [Ident («namespace».Short (implode (lit "ag32_encode"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Short (implode (lit "Jump"))))
                  [Con none
                      [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                        Con none
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                Lit (Word8 (n2w 2))],
                            Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 16))]]]],
                App ListAppend
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ag32_jump_constant"))),
                        Con none
                          [Lit (Word8 (n2w 252)),
                            Con none
                              [Ident («namespace».Short (implode (lit "v1"))),
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Normal"))))
                          [Con none
                              [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                                Con none
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v3")))],
                                        Lit (Word8 (n2w 2))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Reg"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v3")))],
                                                Lit (Word8 (n2w 2))]],
                                        Con (some («namespace».Short (implode (lit "Reg"))))
                                          [Lit (Word8 (n2w 252))]]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: ag32Prog_env_20 = write «ag32_enc_loc» ag32_enc_loc_v ag32Prog_env_19 -/
def ag32Prog_env_20 : sem_env v := write (implode (lit "ag32_enc_loc")) ag32_enc_loc_v ag32Prog_env_19

/- HOL4: ag32_enc_mem_store_v =
  Closure (merge_env ag32Prog_env_20 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [Lit (Word8 252w);
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Storemem»))
                         [Con NONE
                            [Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                             Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Storemem»))
                            [Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_store_v : v :=
  Closure (merge_env ag32Prog_env_20 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [Lit (Word8 (n2w 252)),
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Storemem"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]],
                              Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [Lit (Word8 (n2w 252)),
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Storemem"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_21 = write «ag32_enc_mem_store» ag32_enc_mem_store_v ag32Prog_env_20 -/
def ag32Prog_env_21 : sem_env v :=
  write (implode (lit "ag32_enc_mem_store")) ag32_enc_mem_store_v ag32Prog_env_20

/- HOL4: ag32_enc_mem_store8_v =
  Closure (merge_env ag32Prog_env_21 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [Lit (Word8 252w);
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Storemembyte»))
                         [Con NONE
                            [Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                             Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Storemembyte»))
                            [Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_store8_v : v :=
  Closure (merge_env ag32Prog_env_21 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [Lit (Word8 (n2w 252)),
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Storemembyte"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]],
                              Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [Lit (Word8 (n2w 252)),
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Storemembyte"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_22 = write «ag32_enc_mem_store8» ag32_enc_mem_store8_v ag32Prog_env_21 -/
def ag32Prog_env_22 : sem_env v :=
  write (implode (lit "ag32_enc_mem_store8")) ag32_enc_mem_store8_v ag32Prog_env_21

/- HOL4: ag32_enc_mem_store16_v =
  Closure (merge_env ag32Prog_env_22 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [Lit (Word8 252w);
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Storemem»))
                         [Con NONE
                            [Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                             Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Storemem»))
                            [Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_store16_v : v :=
  Closure (merge_env ag32Prog_env_22 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [Lit (Word8 (n2w 252)),
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Storemem"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]],
                              Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [Lit (Word8 (n2w 252)),
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Storemem"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_23 = write «ag32_enc_mem_store16» ag32_enc_mem_store16_v ag32Prog_env_22 -/
def ag32Prog_env_23 : sem_env v :=
  write (implode (lit "ag32_enc_mem_store16")) ag32_enc_mem_store16_v ag32Prog_env_22

/- HOL4: ag32_enc_mem_store32_v =
  Closure (merge_env ag32Prog_env_23 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [Lit (Word8 252w);
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Storemem»))
                         [Con NONE
                            [Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                             Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Storemem»))
                            [Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]; Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_store32_v : v :=
  Closure (merge_env ag32Prog_env_23 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [Lit (Word8 (n2w 252)),
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Storemem"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]],
                              Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [Lit (Word8 (n2w 252)),
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Storemem"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_24 = write «ag32_enc_mem_store32» ag32_enc_mem_store32_v ag32Prog_env_23 -/
def ag32Prog_env_24 : sem_env v :=
  write (implode (lit "ag32_enc_mem_store32")) ag32_enc_mem_store32_v ag32Prog_env_23

/- HOL4: ag32_enc_mem_load_v =
  Closure (merge_env ag32Prog_env_24 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Loadmem»))
                         [Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                       Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadmem»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                          Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_load_v : v :=
  Closure (merge_env ag32Prog_env_24 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Loadmem"))))
                        [Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Loadmem"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_25 = write «ag32_enc_mem_load» ag32_enc_mem_load_v ag32Prog_env_24 -/
def ag32Prog_env_25 : sem_env v :=
  write (implode (lit "ag32_enc_mem_load")) ag32_enc_mem_load_v ag32Prog_env_24

/- HOL4: ag32_enc_mem_load8_v =
  Closure (merge_env ag32Prog_env_25 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Loadmembyte»))
                         [Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                       Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadmembyte»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                          Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_load8_v : v :=
  Closure (merge_env ag32Prog_env_25 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Loadmembyte"))))
                        [Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Loadmembyte"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_26 = write «ag32_enc_mem_load8» ag32_enc_mem_load8_v ag32Prog_env_25 -/
def ag32Prog_env_26 : sem_env v :=
  write (implode (lit "ag32_enc_mem_load8")) ag32_enc_mem_load8_v ag32Prog_env_25

/- HOL4: ag32_enc_mem_load16_v =
  Closure (merge_env ag32Prog_env_26 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Loadmem»))
                         [Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                       Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadmem»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                          Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_load16_v : v :=
  Closure (merge_env ag32Prog_env_26 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Loadmem"))))
                        [Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Loadmem"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_27 = write «ag32_enc_mem_load16» ag32_enc_mem_load16_v ag32Prog_env_26 -/
def ag32Prog_env_27 : sem_env v :=
  write (implode (lit "ag32_enc_mem_load16")) ag32_enc_mem_load16_v ag32Prog_env_26

/- HOL4: ag32_enc_mem_load32_v =
  Closure (merge_env ag32Prog_env_27 init_env) «v4»
    (Fun «v5»
       (Fun «v6»
          (If
             (Log Andalso (App (Test (Compare Leq) IntT) [Lit (IntLit (-32)); Var (Short «v6»)])
                (App (Test (Compare Lt) IntT) [Var (Short «v6»); Lit (IntLit 32)]))
             (App Opapp
                [Var (Short «ag32_encode»);
                 Con (SOME (Short «::»))
                   [Con (SOME (Short «Normal»))
                      [Con NONE
                         [Con (SOME (Short «Fadd»)) [];
                          Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Loadmem»))
                         [Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                             Con (SOME (Short «Reg»))
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                       Con (SOME (Short «[]»)) []]]])
             (App Opapp
                [Var (Short «ag32_encode»);
                 App ListAppend
                   [If
                      (Log Andalso
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test (Compare Leq) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                      Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                         (Log Orelse
                            (Log Andalso
                               (App (Test Equal BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                   App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]])
                               (App (Test (Compare Lt) IntT)
                                  [App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 32w)]];
                                   App (FromTo (WordT W64) IntT)
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                            (Log Andalso
                               (App (Arith Not BoolT)
                                  [App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                               (App (Test Equal (WordT W64))
                                  [App (Arith And (WordT W64))
                                     [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                   Lit (Word64 0w)]))))
                      (Let (SOME «v3»)
                         (If
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Con NONE
                               [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]])
                            (Con NONE
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                App (Arith Sub (WordT W64))
                                  [Lit (Word64 0w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)]]]))
                         (Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con (SOME (Short «::»))
                                [Con (SOME (Short «Loadconstant»))
                                   [Con NONE
                                      [Lit (Word8 252w);
                                       Con NONE
                                         [Var (Short «v2»);
                                          App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                 Con (SOME (Short «[]»)) []])]))
                      (Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadconstant»))
                            [Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                      Lit (Word64 9w)]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadupperconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v6»)]; Lit (Word64 32w)];
                                               Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                      Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v5»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Loadmem»))
                            [Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)];
                                Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v4»)]; Lit (Word8 2w)]]]];
                          Con (SOME (Short «[]»)) []]]]])))) -/
def ag32_enc_mem_load32_v : v :=
  Closure (merge_env ag32Prog_env_27 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v6"))
        (If
          (Log Andalso
            (App (Test (Compare Leq) IntT)
              [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v6")))])
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 32))]))
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Normal"))))
                    [Con none
                        [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                          Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word8 (n2w 2))]],
                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v6")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))]]],
                                          Lit (Word8 (n2w 2))]]]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Loadmem"))))
                        [Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                  Lit (Word8 (n2w 2))],
                              Con (some («namespace».Short (implode (lit "Reg"))))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [If
                    (Log Andalso
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith ast.Sub (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                      Lit (Word64 (n2w 32))],
                                  Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))])))
                      (Log Orelse
                        (Log Andalso
                          (App (Test ast.Equal BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))],
                              App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 32))]],
                              App (FromTo (WordT W64) IntT)
                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                    [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                        (Log Andalso
                          (App (ast.Arith ast.Not BoolT)
                            [App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))]])
                          (App (Test ast.Equal (WordT W64))
                            [App (ast.Arith ast.And (WordT W64))
                                [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                              Lit (Word64 (n2w 0))]))))
                    (Let (some (implode (lit "v3")))
                      (If
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v6")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Con none
                          [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                              [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word64 (n2w 32))]])
                        (Con none
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                            App (ast.Arith ast.Sub (WordT W64))
                              [Lit (Word64 (n2w 0)),
                                App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v6")))],
                                    Lit (Word64 (n2w 32))]]]))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                  [Con none
                                      [Lit (Word8 (n2w 252)),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 9))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]))
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                          [Con none
                              [Lit (Word8 (n2w 252)),
                                Con none
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9))]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                              [Con none
                                  [Lit (Word8 (n2w 252)),
                                    App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (ast.Arith ast.And (WordT W64))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 55))],
                                                Lit (Word64 (n2w 32))],
                                            Lit (Word64 (n2w 2194728288256))],
                                        Lit (Word64 (n2w 23))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Normal"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "Reg"))))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word8 (n2w 2))]],
                                      Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Loadmem"))))
                            [Con none
                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                    [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                      Lit (Word8 (n2w 2))],
                                  Con (some («namespace».Short (implode (lit "Reg"))))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v4")))],
                                          Lit (Word8 (n2w 2))]]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))

/- HOL4: ag32Prog_env_28 = write «ag32_enc_mem_load32» ag32_enc_mem_load32_v ag32Prog_env_27 -/
def ag32Prog_env_28 : sem_env v :=
  write (implode (lit "ag32_enc_mem_load32")) ag32_enc_mem_load32_v ag32Prog_env_27

/- HOL4: ag32_enc_binop_imm_v =
  Closure (merge_env ag32Prog_env_28 init_env) «v4»
    (Fun «v6»
       (Fun «v7»
          (Fun «v5»
             (If
                (Log Andalso
                   (Log Orelse
                      (Log Andalso
                         (App (Test Equal BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x2000000000w)];
                                   Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                             App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                   Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                         (App (Test (Compare Leq) IntT)
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x2000000000w)];
                                   Lit (Word64 32w)]];
                             App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                   Lit (Word64 32w)]]]))
                      (Log Andalso
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith Sub (WordT W64)) [Lit (Word64 0w); Lit (Word64 0x2000000000w)];
                                   Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                   (Log Orelse
                      (Log Andalso
                         (App (Test Equal BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                   Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                             App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [Lit (Word64 0x2000000000w); Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                         (App (Test (Compare Lt) IntT)
                            [App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                   Lit (Word64 32w)]];
                             App (FromTo (WordT W64) IntT)
                               [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0x2000000000w); Lit (Word64 32w)]]]))
                      (Log Andalso
                         (App (Arith Not BoolT)
                            [App (Test Equal (WordT W64))
                               [App (Arith And (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                   Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                         (App (Test Equal (WordT W64))
                            [App (Arith And (WordT W64)) [Lit (Word64 0x2000000000w); Lit (Word64 0x8000000000000000w)];
                             Lit (Word64 0w)]))))
                (App Opapp
                   [Var (Short «ag32_encode1»);
                    Con (SOME (Short «Normal»))
                      [Con NONE
                         [App Opapp [Var (Short «ag32_bop»); Var (Short «v4»)];
                          Con NONE
                            [App (Arith (Shift Lsl) (WordT W8))
                               [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 2w)];
                             Con NONE
                               [Con (SOME (Short «Reg»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 2w)]];
                                Con (SOME (Short «Imm»))
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8))
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]]])
                (App Opapp
                   [Var (Short «ag32_encode»);
                    App ListAppend
                      [If
                         (Log Andalso
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith Sub (WordT W64))
                                              [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test (Compare Leq) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith Sub (WordT W64))
                                              [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)]; Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith Sub (WordT W64))
                                              [Lit (Word64 0w); Lit (Word64 0x7FFFFF00000000w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                         Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                            (Log Orelse
                               (Log Andalso
                                  (App (Test Equal BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                      App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                         Lit (Word64 0w)]])
                                  (App (Test (Compare Lt) IntT)
                                     [App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                            Lit (Word64 32w)]];
                                      App (FromTo (WordT W64) IntT)
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 32w)]]]))
                               (Log Andalso
                                  (App (Arith Not BoolT)
                                     [App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                  (App (Test Equal (WordT W64))
                                     [App (Arith And (WordT W64))
                                        [Lit (Word64 0x7FFFFF00000000w); Lit (Word64 0x8000000000000000w)];
                                      Lit (Word64 0w)]))))
                         (Let (SOME «v3»)
                            (If
                               (Log Orelse
                                  (Log Andalso
                                     (App (Test Equal BoolT)
                                        [App (Test Equal (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)];
                                         App (Test Equal (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                               Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                     (App (Test (Compare Leq) IntT)
                                        [App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64)) [Lit (Word64 0w); Lit (Word64 32w)]];
                                         App (FromTo (WordT W64) IntT)
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (Arith (Shift Lsl) (WordT W64))
                                                 [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                               Lit (Word64 32w)]]]))
                                  (Log Andalso
                                     (App (Arith Not BoolT)
                                        [App (Test Equal (WordT W64))
                                           [App (Arith And (WordT W64))
                                              [Lit (Word64 0w); Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)]])
                                     (App (Test Equal (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                            Lit (Word64 0x8000000000000000w)]; Lit (Word64 0w)])))
                               (Con NONE
                                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith (Shift Lsl) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)]])
                               (Con NONE
                                  [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                   App (Arith Sub (WordT W64))
                                     [Lit (Word64 0w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)]]]))
                            (Mat (Var (Short «v3»))
                               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Short «Loadconstant»))
                                      [Con NONE
                                         [Lit (Word8 252w);
                                          Con NONE
                                            [Var (Short «v2»);
                                             App (Arith (Shift Lsl) (WordT W64)) [Var (Short «v1»); Lit (Word64 9w)]]]];
                                    Con (SOME (Short «[]»)) []])]))
                         (Con (SOME (Short «::»))
                            [Con (SOME (Short «Loadconstant»))
                               [Con NONE
                                  [Lit (Word8 252w);
                                   Con NONE
                                     [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                                  Lit (Word64 32w)]; Lit (Word64 32w)]; Lit (Word64 0x7FFFFF00000000w)];
                                         Lit (Word64 9w)]]]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Short «Loadupperconstant»))
                                  [Con NONE
                                     [Lit (Word8 252w);
                                      App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith And (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (Arith (Shift Lsl) (WordT W64))
                                                    [App (FromTo IntT (WordT W64)) [Var (Short «v5»)]; Lit (Word64 32w)];
                                                  Lit (Word64 55w)]; Lit (Word64 32w)]; Lit (Word64 0x1FF00000000w)];
                                         Lit (Word64 23w)]]]; Con (SOME (Short «[]»)) []]]);
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Normal»))
                            [Con NONE
                               [App Opapp [Var (Short «ag32_bop»); Var (Short «v4»)];
                                Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 2w)];
                                   Con NONE
                                     [Con (SOME (Short «Reg»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 2w)]];
                                      Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]]]; Con (SOME (Short «[]»)) []]]]))))) -/
def ag32_enc_binop_imm_v : v :=
  Closure (merge_env ag32Prog_env_28 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v7"))
        (Fun (implode (lit "v5"))
          (If
            (Log Andalso
              (Log Orelse
                (Log Andalso
                  (App (Test ast.Equal BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith ast.Sub (WordT W64))
                                [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 137438953472))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))],
                      App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test (Compare Leq) IntT)
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith ast.Sub (WordT W64))
                                [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 137438953472))],
                              Lit (Word64 (n2w 32))]],
                      App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 32))]]]))
                (Log Andalso
                  (App (ast.Arith ast.Not BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith ast.Sub (WordT W64))
                                [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 137438953472))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 9223372036854775808))],
                      Lit (Word64 (n2w 0))])))
              (Log Orelse
                (Log Andalso
                  (App (Test ast.Equal BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))],
                      App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [Lit (Word64 (n2w 137438953472)), Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test (Compare Lt) IntT)
                    [App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 32))]],
                      App (FromTo (WordT W64) IntT)
                        [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                            [Lit (Word64 (n2w 137438953472)), Lit (Word64 (n2w 32))]]]))
                (Log Andalso
                  (App (ast.Arith ast.Not BoolT)
                    [App (Test ast.Equal (WordT W64))
                        [App (ast.Arith ast.And (WordT W64))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 32))],
                              Lit (Word64 (n2w 9223372036854775808))],
                          Lit (Word64 (n2w 0))]])
                  (App (Test ast.Equal (WordT W64))
                    [App (ast.Arith ast.And (WordT W64))
                        [Lit (Word64 (n2w 137438953472)), Lit (Word64 (n2w 9223372036854775808))],
                      Lit (Word64 (n2w 0))]))))
            (App Opapp
              [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                Con (some («namespace».Short (implode (lit "Normal"))))
                  [Con none
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ag32_bop"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Con none
                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                              [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v6")))],
                                Lit (Word8 (n2w 2))],
                            Con none
                              [Con (some («namespace».Short (implode (lit "Reg"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v7")))],
                                        Lit (Word8 (n2w 2))]],
                                Con (some («namespace».Short (implode (lit "Imm"))))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8))
                                          [App (FromTo (WordT W64) IntT)
                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                      [App (FromTo IntT (WordT W64))
                                                          [Ident («namespace».Short (implode (lit "v5")))],
                                                        Lit (Word64 (n2w 32))],
                                                    Lit (Word64 (n2w 32))]]],
                                        Lit (Word8 (n2w 2))]]]]]]])
            (App Opapp
              [Ident («namespace».Short (implode (lit "ag32_encode"))),
                App ListAppend
                  [If
                      (Log Andalso
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Sub (WordT W64))
                                          [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v5")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Leq) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith ast.Sub (WordT W64))
                                          [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v5")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith ast.Sub (WordT W64))
                                          [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 36028792723996672))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                      [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                        Lit (Word64 (n2w 32))],
                                    Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))])))
                        (Log Orelse
                          (Log Andalso
                            (App (Test ast.Equal BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v5")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))],
                                App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test (Compare Lt) IntT)
                              [App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v5")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 32))]],
                                App (FromTo (WordT W64) IntT)
                                  [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                      [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 32))]]]))
                          (Log Andalso
                            (App (ast.Arith ast.Not BoolT)
                              [App (Test ast.Equal (WordT W64))
                                  [App (ast.Arith ast.And (WordT W64))
                                      [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                          [App (FromTo IntT (WordT W64))
                                              [Ident («namespace».Short (implode (lit "v5")))],
                                            Lit (Word64 (n2w 32))],
                                        Lit (Word64 (n2w 9223372036854775808))],
                                    Lit (Word64 (n2w 0))]])
                            (App (Test ast.Equal (WordT W64))
                              [App (ast.Arith ast.And (WordT W64))
                                  [Lit (Word64 (n2w 36028792723996672)), Lit (Word64 (n2w 9223372036854775808))],
                                Lit (Word64 (n2w 0))]))))
                      (Let (some (implode (lit "v3")))
                        (If
                          (Log Orelse
                            (Log Andalso
                              (App (Test ast.Equal BoolT)
                                [App (Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                      Lit (Word64 (n2w 0))],
                                  App (Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 9223372036854775808))],
                                      Lit (Word64 (n2w 0))]])
                              (App (Test (Compare Leq) IntT)
                                [App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 32))]],
                                  App (FromTo (WordT W64) IntT)
                                    [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                            [App (FromTo IntT (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v5")))],
                                              Lit (Word64 (n2w 32))],
                                          Lit (Word64 (n2w 32))]]]))
                            (Log Andalso
                              (App (ast.Arith ast.Not BoolT)
                                [App (Test ast.Equal (WordT W64))
                                    [App (ast.Arith ast.And (WordT W64))
                                        [Lit (Word64 (n2w 0)), Lit (Word64 (n2w 9223372036854775808))],
                                      Lit (Word64 (n2w 0))]])
                              (App (Test ast.Equal (WordT W64))
                                [App (ast.Arith ast.And (WordT W64))
                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                          Lit (Word64 (n2w 32))],
                                      Lit (Word64 (n2w 9223372036854775808))],
                                  Lit (Word64 (n2w 0))])))
                          (Con none
                            [App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                  Lit (Word64 (n2w 32))]])
                          (Con none
                            [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                              App (ast.Arith ast.Sub (WordT W64))
                                [Lit (Word64 (n2w 0)),
                                  App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                    [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v5")))],
                                      Lit (Word64 (n2w 32))]]]))
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                                    [Con none
                                        [Lit (Word8 (n2w 252)),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Lit (Word64 (n2w 9))]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])]))
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Short (implode (lit "Loadconstant"))))
                            [Con none
                                [Lit (Word8 (n2w 252)),
                                  Con none
                                    [App (Test (Compare Lt) IntT)
                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v5")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 32))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 36028792723996672))],
                                          Lit (Word64 (n2w 9))]]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Loadupperconstant"))))
                                [Con none
                                    [Lit (Word8 (n2w 252)),
                                      App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                        [App (ast.Arith ast.And (WordT W64))
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                        [App (FromTo IntT (WordT W64))
                                                            [Ident («namespace».Short (implode (lit "v5")))],
                                                          Lit (Word64 (n2w 32))],
                                                      Lit (Word64 (n2w 55))],
                                                  Lit (Word64 (n2w 32))],
                                              Lit (Word64 (n2w 2194728288256))],
                                          Lit (Word64 (n2w 23))]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "Normal"))))
                          [Con none
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "ag32_bop"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                Con none
                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                      [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v6")))],
                                        Lit (Word8 (n2w 2))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Reg"))))
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v7")))],
                                                Lit (Word8 (n2w 2))]],
                                        Con (some («namespace».Short (implode (lit "Reg"))))
                                          [Lit (Word8 (n2w 252))]]]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]])))))

/- HOL4: ag32Prog_env_29 = write «ag32_enc_binop_imm» ag32_enc_binop_imm_v ag32Prog_env_28 -/
def ag32Prog_env_29 : sem_env v :=
  write (implode (lit "ag32_enc_binop_imm")) ag32_enc_binop_imm_v ag32Prog_env_28

/- HOL4: ag32Prog_env_30 =
  write_cons «Imm_1» (1,TypeStamp «Imm_1» 61 1) (write_cons «Reg_1» (1,TypeStamp «Reg_1» 61 0) ag32Prog_env_29) -/
def ag32Prog_env_30 : sem_env v :=
  write_cons (implode (lit "Imm_1")) (1, TypeStamp (implode (lit "Imm_1")) 61 1)
    (write_cons (implode (lit "Reg_1")) (1, TypeStamp (implode (lit "Reg_1")) 61 0) ag32Prog_env_29)

/- HOL4: ag32Prog_env_31 =
  write_cons «Idiv» (4,TypeStamp «Idiv» 62 9)
    (write_cons «Imul» (4,TypeStamp «Imul» 62 8)
       (write_cons «Suboverflow» (4,TypeStamp «Suboverflow» 62 7)
          (write_cons «Addoverflow» (4,TypeStamp «Addoverflow» 62 6)
             (write_cons «Addcarry» (4,TypeStamp «Addcarry» 62 5)
                (write_cons «Longdiv» (5,TypeStamp «Longdiv» 62 4)
                   (write_cons «Longmul» (4,TypeStamp «Longmul» 62 3)
                      (write_cons «Div_1» (3,TypeStamp «Div_1» 62 2)
                         (write_cons «Shift_1» (4,TypeStamp «Shift_1» 62 1)
                            (write_cons «Binop» (4,TypeStamp «Binop» 62 0) ag32Prog_env_30))))))))) -/
def ag32Prog_env_31 : sem_env v :=
  write_cons (implode (lit "Idiv")) (4, TypeStamp (implode (lit "Idiv")) 62 9)
    (write_cons (implode (lit "Imul")) (4, TypeStamp (implode (lit "Imul")) 62 8)
      (write_cons (implode (lit "Suboverflow")) (4, TypeStamp (implode (lit "Suboverflow")) 62 7)
        (write_cons (implode (lit "Addoverflow")) (4, TypeStamp (implode (lit "Addoverflow")) 62 6)
          (write_cons (implode (lit "Addcarry")) (4, TypeStamp (implode (lit "Addcarry")) 62 5)
            (write_cons (implode (lit "Longdiv")) (5, TypeStamp (implode (lit "Longdiv")) 62 4)
              (write_cons (implode (lit "Longmul")) (4, TypeStamp (implode (lit "Longmul")) 62 3)
                (write_cons (implode (lit "Div_1")) (3, TypeStamp (implode (lit "Div_1")) 62 2)
                  (write_cons (implode (lit "Shift_1")) (4, TypeStamp (implode (lit "Shift_1")) 62 1)
                    (write_cons (implode (lit "Binop")) (4, TypeStamp (implode (lit "Binop")) 62 0)
                      ag32Prog_env_30)))))))))

/- HOL4: ag32Prog_env_32 =
  write_cons «Store32» (0,TypeStamp «Store32» 63 7)
    (write_cons «Store16» (0,TypeStamp «Store16» 63 6)
       (write_cons «Store8» (0,TypeStamp «Store8» 63 5)
          (write_cons «Store» (0,TypeStamp «Store» 63 4)
             (write_cons «Load32» (0,TypeStamp «Load32» 63 3)
                (write_cons «Load16» (0,TypeStamp «Load16» 63 2)
                   (write_cons «Load8» (0,TypeStamp «Load8» 63 1)
                      (write_cons «Load» (0,TypeStamp «Load» 63 0) ag32Prog_env_31))))))) -/
def ag32Prog_env_32 : sem_env v :=
  write_cons (implode (lit "Store32")) (0, TypeStamp (implode (lit "Store32")) 63 7)
    (write_cons (implode (lit "Store16")) (0, TypeStamp (implode (lit "Store16")) 63 6)
      (write_cons (implode (lit "Store8")) (0, TypeStamp (implode (lit "Store8")) 63 5)
        (write_cons (implode (lit "Store")) (0, TypeStamp (implode (lit "Store")) 63 4)
          (write_cons (implode (lit "Load32")) (0, TypeStamp (implode (lit "Load32")) 63 3)
            (write_cons (implode (lit "Load16")) (0, TypeStamp (implode (lit "Load16")) 63 2)
              (write_cons (implode (lit "Load8")) (0, TypeStamp (implode (lit "Load8")) 63 1)
                (write_cons (implode (lit "Load")) (0, TypeStamp (implode (lit "Load")) 63 0) ag32Prog_env_31)))))))

/- HOL4: ag32Prog_env_33 = write_cons «Addr» (2,TypeStamp «Addr» 64 0) ag32Prog_env_32 -/
def ag32Prog_env_33 : sem_env v :=
  write_cons (implode (lit "Addr")) (2, TypeStamp (implode (lit "Addr")) 64 0) ag32Prog_env_32

/- HOL4: ag32Prog_env_34 =
  write_cons «Fpfromint» (2,TypeStamp «Fpfromint» 65 15)
    (write_cons «Fptoint» (2,TypeStamp «Fptoint» 65 14)
       (write_cons «Fpmovfromreg» (3,TypeStamp «Fpmovfromreg» 65 13)
          (write_cons «Fpmovtoreg» (3,TypeStamp «Fpmovtoreg» 65 12)
             (write_cons «Fpmov» (2,TypeStamp «Fpmov» 65 11)
                (write_cons «Fpfma» (3,TypeStamp «Fpfma» 65 10)
                   (write_cons «Fpdiv» (3,TypeStamp «Fpdiv» 65 9)
                      (write_cons «Fpmul» (3,TypeStamp «Fpmul» 65 8)
                         (write_cons «Fpsub» (3,TypeStamp «Fpsub» 65 7)
                            (write_cons «Fpadd» (3,TypeStamp «Fpadd» 65 6)
                               (write_cons «Fpsqrt» (2,TypeStamp «Fpsqrt» 65 5)
                                  (write_cons «Fpneg» (2,TypeStamp «Fpneg» 65 4)
                                     (write_cons «Fpabs» (2,TypeStamp «Fpabs» 65 3)
                                        (write_cons «Fpequal» (3,TypeStamp «Fpequal» 65 2)
                                           (write_cons «Fplessequal» (3,TypeStamp «Fplessequal» 65 1)
                                              (write_cons «Fpless» (3,TypeStamp «Fpless» 65 0) ag32Prog_env_33))))))))))))))) -/
def ag32Prog_env_34 : sem_env v :=
  write_cons (implode (lit "Fpfromint")) (2, TypeStamp (implode (lit "Fpfromint")) 65 15)
    (write_cons (implode (lit "Fptoint")) (2, TypeStamp (implode (lit "Fptoint")) 65 14)
      (write_cons (implode (lit "Fpmovfromreg")) (3, TypeStamp (implode (lit "Fpmovfromreg")) 65 13)
        (write_cons (implode (lit "Fpmovtoreg")) (3, TypeStamp (implode (lit "Fpmovtoreg")) 65 12)
          (write_cons (implode (lit "Fpmov")) (2, TypeStamp (implode (lit "Fpmov")) 65 11)
            (write_cons (implode (lit "Fpfma")) (3, TypeStamp (implode (lit "Fpfma")) 65 10)
              (write_cons (implode (lit "Fpdiv")) (3, TypeStamp (implode (lit "Fpdiv")) 65 9)
                (write_cons (implode (lit "Fpmul")) (3, TypeStamp (implode (lit "Fpmul")) 65 8)
                  (write_cons (implode (lit "Fpsub")) (3, TypeStamp (implode (lit "Fpsub")) 65 7)
                    (write_cons (implode (lit "Fpadd")) (3, TypeStamp (implode (lit "Fpadd")) 65 6)
                      (write_cons (implode (lit "Fpsqrt")) (2, TypeStamp (implode (lit "Fpsqrt")) 65 5)
                        (write_cons (implode (lit "Fpneg")) (2, TypeStamp (implode (lit "Fpneg")) 65 4)
                          (write_cons (implode (lit "Fpabs")) (2, TypeStamp (implode (lit "Fpabs")) 65 3)
                            (write_cons (implode (lit "Fpequal")) (3, TypeStamp (implode (lit "Fpequal")) 65 2)
                              (write_cons (implode (lit "Fplessequal"))
                                (3, TypeStamp (implode (lit "Fplessequal")) 65 1)
                                (write_cons (implode (lit "Fpless")) (3, TypeStamp (implode (lit "Fpless")) 65 0)
                                  ag32Prog_env_33)))))))))))))))

/- HOL4: ag32Prog_env_35 =
  write_cons «Fp» (1,TypeStamp «Fp» 66 4)
    (write_cons «Mem» (3,TypeStamp «Mem» 66 3)
       (write_cons «Arith» (1,TypeStamp «Arith» 66 2)
          (write_cons «Const_1» (2,TypeStamp «Const_1» 66 1)
             (write_cons «Skip» (0,TypeStamp «Skip» 66 0) ag32Prog_env_34)))) -/
def ag32Prog_env_35 : sem_env v :=
  write_cons (implode (lit "Fp")) (1, TypeStamp (implode (lit "Fp")) 66 4)
    (write_cons (implode (lit "Mem")) (3, TypeStamp (implode (lit "Mem")) 66 3)
      (write_cons (implode (lit "Arith")) (1, TypeStamp (implode (lit "Arith")) 66 2)
        (write_cons (implode (lit "Const_1")) (2, TypeStamp (implode (lit "Const_1")) 66 1)
          (write_cons (implode (lit "Skip")) (0, TypeStamp (implode (lit "Skip")) 66 0) ag32Prog_env_34))))

/- HOL4: ag32Prog_env_36 =
  write_cons «Loc» (2,TypeStamp «Loc» 67 5)
    (write_cons «Jumpreg» (1,TypeStamp «Jumpreg» 67 4)
       (write_cons «Call» (1,TypeStamp «Call» 67 3)
          (write_cons «Jumpcmp» (4,TypeStamp «Jumpcmp» 67 2)
             (write_cons «Jump_1» (1,TypeStamp «Jump_1» 67 1)
                (write_cons «Inst» (1,TypeStamp «Inst» 67 0) ag32Prog_env_35))))) -/
def ag32Prog_env_36 : sem_env v :=
  write_cons (implode (lit "Loc")) (2, TypeStamp (implode (lit "Loc")) 67 5)
    (write_cons (implode (lit "Jumpreg")) (1, TypeStamp (implode (lit "Jumpreg")) 67 4)
      (write_cons (implode (lit "Call")) (1, TypeStamp (implode (lit "Call")) 67 3)
        (write_cons (implode (lit "Jumpcmp")) (4, TypeStamp (implode (lit "Jumpcmp")) 67 2)
          (write_cons (implode (lit "Jump_1")) (1, TypeStamp (implode (lit "Jump_1")) 67 1)
            (write_cons (implode (lit "Inst")) (1, TypeStamp (implode (lit "Inst")) 67 0) ag32Prog_env_35)))))

/- HOL4: ag32_enc_v =
  Closure (merge_env ag32Prog_env_36 init_env) «v66»
    (Mat (Var (Short «v66»))
       [(Pcon (SOME (Short «Inst»)) [Pvar «v54»],
         Mat (Var (Short «v54»))
           [(Pcon (SOME (Short «Skip»)) [],
             App Opapp
               [Var (Short «ag32_encode1»);
                Con (SOME (Short «Normal»))
                  [Con NONE
                     [Con (SOME (Short «For»)) [];
                      Con NONE
                        [Lit (Word8 0w);
                         Con NONE [Con (SOME (Short «Reg»)) [Lit (Word8 0w)]; Con (SOME (Short «Imm»)) [Lit (Word8 0w)]]]]]]);
            (Pcon (SOME (Short «Const_1»)) [Pvar «v2»; Pvar «v1»],
             App Opapp [App Opapp [Var (Short «ag32_enc_const»); Var (Short «v2»)]; Var (Short «v1»)]);
            (Pcon (SOME (Short «Arith»)) [Pvar «v47»],
             Mat (Var (Short «v47»))
               [(Pcon (SOME (Short «Binop»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v5»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v3»],
                     App Opapp
                       [Var (Short «ag32_encode1»);
                        Con (SOME (Short «Normal»))
                          [Con NONE
                             [App Opapp [Var (Short «ag32_bop»); Var (Short «v8»)];
                              Con NONE
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8)) [Var (Short «v7»)]; Lit (Word8 2w)];
                                 Con NONE
                                   [Con (SOME (Short «Reg»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8)) [Var (Short «v6»)]; Lit (Word8 2w)]];
                                    Con (SOME (Short «Reg»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8)) [Var (Short «v3»)]; Lit (Word8 2w)]]]]]]]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v4»],
                     App Opapp
                       [App Opapp
                          [App Opapp [App Opapp [Var (Short «ag32_enc_binop_imm»); Var (Short «v8»)]; Var (Short «v7»)];
                           Var (Short «v6»)]; Var (Short «v4»)])]);
                (Pcon (SOME (Short «Shift_1»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon (SOME (Short «Reg_1»)) [Pvar «v9»],
                     App Opapp
                       [Var (Short «ag32_encode1»);
                        Con (SOME (Short «Shift»))
                          [Con NONE
                             [App Opapp [Var (Short «ag32_sh»); Var (Short «v14»)];
                              Con NONE
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8)) [Var (Short «v13»)]; Lit (Word8 2w)];
                                 Con NONE
                                   [Con (SOME (Short «Reg»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8)) [Var (Short «v12»)]; Lit (Word8 2w)]];
                                    Con (SOME (Short «Reg»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8)) [Var (Short «v9»)]; Lit (Word8 2w)]]]]]]]);
                    (Pcon (SOME (Short «Imm_1»)) [Pvar «v10»],
                     App Opapp
                       [Var (Short «ag32_encode1»);
                        Con (SOME (Short «Shift»))
                          [Con NONE
                             [App Opapp [Var (Short «ag32_sh»); Var (Short «v14»)];
                              Con NONE
                                [App (Arith (Shift Lsl) (WordT W8))
                                   [App (FromTo IntT (WordT W8)) [Var (Short «v13»)]; Lit (Word8 2w)];
                                 Con NONE
                                   [Con (SOME (Short «Reg»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8)) [Var (Short «v12»)]; Lit (Word8 2w)]];
                                    Con (SOME (Short «Imm»))
                                      [App (Arith (Shift Lsl) (WordT W8))
                                         [App (FromTo IntT (WordT W8))
                                            [App (FromTo (WordT W64) IntT)
                                               [App (Arith (Shift Lsr) (WordT W64))
                                                  [App (Arith (Shift Lsl) (WordT W64))
                                                     [App (FromTo IntT (WordT W64)) [Var (Short «v10»)];
                                                      Lit (Word64 32w)]; Lit (Word64 32w)]]]; Lit (Word8 2w)]]]]]]])]);
                (Pcon (SOME (Short «Div_1»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                 App Opapp [Var (Short «ag32_encode1»); Con (SOME (Short «Reservedinstr»)) []]);
                (Pcon (SOME (Short «Longmul»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
                 App Opapp
                   [Var (Short «ag32_encode»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fmulhu»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v21»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v19»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 2w)]]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Normal»))
                            [Con NONE
                               [Con (SOME (Short «Fmul»)) [];
                                Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v20»)]; Lit (Word8 2w)];
                                   Con NONE
                                     [Con (SOME (Short «Reg»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v19»)]; Lit (Word8 2w)]];
                                      Con (SOME (Short «Reg»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v18»)]; Lit (Word8 2w)]]]]]];
                          Con (SOME (Short «[]»)) []]]]);
                (Pcon (SOME (Short «Longdiv»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                 App Opapp [Var (Short «ag32_encode1»); Con (SOME (Short «Reservedinstr»)) []]);
                (Pcon (SOME (Short «Addcarry»)) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                 App Opapp
                   [Var (Short «ag32_encode»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [Lit (Word8 252w);
                                Con NONE
                                  [Con (SOME (Short «Imm»))
                                     [App (Arith Sub (WordT W8)) [Lit (Word8 0w); Lit (Word8 4w)]];
                                   Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v27»)]; Lit (Word8 2w)]]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Normal»))
                            [Con NONE
                               [Con (SOME (Short «Faddwithcarry»)) [];
                                Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v30»)]; Lit (Word8 2w)];
                                   Con NONE
                                     [Con (SOME (Short «Reg»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v29»)]; Lit (Word8 2w)]];
                                      Con (SOME (Short «Reg»))
                                        [App (Arith (Shift Lsl) (WordT W8))
                                           [App (FromTo IntT (WordT W8)) [Var (Short «v28»)]; Lit (Word8 2w)]]]]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Short «Normal»))
                               [Con NONE
                                  [Con (SOME (Short «Fcarry»)) [];
                                   Con NONE
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v27»)]; Lit (Word8 2w)];
                                      Con NONE
                                        [Con (SOME (Short «Imm»)) [Lit (Word8 0w)];
                                         Con (SOME (Short «Imm»)) [Lit (Word8 0w)]]]]]; Con (SOME (Short «[]»)) []]]]]);
                (Pcon (SOME (Short «Addoverflow»)) [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                 App Opapp
                   [Var (Short «ag32_encode»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fadd»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v34»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v33»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v32»)]; Lit (Word8 2w)]]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Normal»))
                            [Con NONE
                               [Con (SOME (Short «Foverflow»)) [];
                                Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v31»)]; Lit (Word8 2w)];
                                   Con NONE
                                     [Con (SOME (Short «Imm»)) [Lit (Word8 0w)];
                                      Con (SOME (Short «Imm»)) [Lit (Word8 0w)]]]]]; Con (SOME (Short «[]»)) []]]]);
                (Pcon (SOME (Short «Suboverflow»)) [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»],
                 App Opapp
                   [Var (Short «ag32_encode»);
                    Con (SOME (Short «::»))
                      [Con (SOME (Short «Normal»))
                         [Con NONE
                            [Con (SOME (Short «Fsub»)) [];
                             Con NONE
                               [App (Arith (Shift Lsl) (WordT W8))
                                  [App (FromTo IntT (WordT W8)) [Var (Short «v38»)]; Lit (Word8 2w)];
                                Con NONE
                                  [Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v37»)]; Lit (Word8 2w)]];
                                   Con (SOME (Short «Reg»))
                                     [App (Arith (Shift Lsl) (WordT W8))
                                        [App (FromTo IntT (WordT W8)) [Var (Short «v36»)]; Lit (Word8 2w)]]]]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Short «Normal»))
                            [Con NONE
                               [Con (SOME (Short «Foverflow»)) [];
                                Con NONE
                                  [App (Arith (Shift Lsl) (WordT W8))
                                     [App (FromTo IntT (WordT W8)) [Var (Short «v35»)]; Lit (Word8 2w)];
                                   Con NONE
                                     [Con (SOME (Short «Imm»)) [Lit (Word8 0w)];
                                      Con (SOME (Short «Imm»)) [Lit (Word8 0w)]]]]]; Con (SOME (Short «[]»)) []]]]);
                (Pcon (SOME (Short «Imul»)) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                 App Opapp [Var (Short «ag32_encode1»); Con (SOME (Short «Reservedinstr»)) []]);
                (Pcon (SOME (Short «Idiv»)) [Pvar «v46»; Pvar «v45»; Pvar «v44»; Pvar «v43»],
                 App Opapp [Var (Short «ag32_encode1»); Con (SOME (Short «Reservedinstr»)) []])]);
            (Pcon (SOME (Short «Mem»)) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
             Mat (Var (Short «v50»))
               [(Pcon (SOME (Short «Addr»)) [Pvar «v49»; Pvar «v48»],
                 Mat (Var (Short «v52»))
                   [(Pcon (SOME (Short «Load»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_load»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_load8»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_load»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Load32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_load»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_store»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store8»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_store8»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store16»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_store»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)]);
                    (Pcon (SOME (Short «Store32»)) [],
                     App Opapp
                       [App Opapp [App Opapp [Var (Short «ag32_enc_mem_store»); Var (Short «v51»)]; Var (Short «v49»)];
                        Var (Short «v48»)])])]);
            (Pcon (SOME (Short «Fp»)) [Pvar «v53»],
             App Opapp [Var (Short «ag32_encode1»); Con (SOME (Short «Reservedinstr»)) []])]);
        (Pcon (SOME (Short «Jump_1»)) [Pvar «v55»],
         App Opapp
           [Var (Short «ag32_encode»);
            App ListAppend
              [App Opapp
                 [Var (Short «ag32_jump_constant»);
                  Con NONE
                    [Lit (Word8 252w);
                     Con NONE
                       [App (Arith (Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Var (Short «v55»)]; Lit (Word64 32w)];
                        App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]];
               Con (SOME (Short «::»))
                 [Con (SOME (Short «Jump»))
                    [Con NONE
                       [Con (SOME (Short «Fadd»)) [];
                        Con NONE [Lit (Word8 252w); Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]];
                  Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Jumpcmp»)) [Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»],
         Mat (Var (Short «v59»))
           [(Pcon (SOME (Short «Reg_1»)) [Pvar «v56»],
             App Opapp
               [App Opapp
                  [App Opapp [App Opapp [Var (Short «ag32_enc_jumpcmp_reg»); Var (Short «v61»)]; Var (Short «v60»)];
                   Var (Short «v56»)]; Var (Short «v58»)]);
            (Pcon (SOME (Short «Imm_1»)) [Pvar «v57»],
             App Opapp
               [App Opapp
                  [App Opapp [App Opapp [Var (Short «ag32_enc_jumpcmp_imm»); Var (Short «v61»)]; Var (Short «v60»)];
                   Var (Short «v57»)]; Var (Short «v58»)])]);
        (Pcon (SOME (Short «Call»)) [Pvar «v62»],
         App Opapp
           [Var (Short «ag32_encode»);
            App ListAppend
              [App Opapp
                 [Var (Short «ag32_jump_constant»);
                  Con NONE
                    [Lit (Word8 252w);
                     Con NONE
                       [App (Arith (Shift Lsl) (WordT W64))
                          [App (FromTo IntT (WordT W64)) [Var (Short «v62»)]; Lit (Word64 32w)];
                        App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]];
               Con (SOME (Short «::»))
                 [Con (SOME (Short «Jump»))
                    [Con NONE
                       [Con (SOME (Short «Fadd»)) [];
                        Con NONE [Lit (Word8 0w); Con (SOME (Short «Reg»)) [Lit (Word8 252w)]]]];
                  Con (SOME (Short «[]»)) []]]]);
        (Pcon (SOME (Short «Jumpreg»)) [Pvar «v63»],
         App Opapp
           [Var (Short «ag32_encode1»);
            Con (SOME (Short «Jump»))
              [Con NONE
                 [Con (SOME (Short «Fsnd»)) [];
                  Con NONE
                    [Lit (Word8 252w);
                     Con (SOME (Short «Reg»))
                       [App (Arith (Shift Lsl) (WordT W8))
                          [App (FromTo IntT (WordT W8)) [Var (Short «v63»)]; Lit (Word8 2w)]]]]]]);
        (Pcon (SOME (Short «Loc»)) [Pvar «v65»; Pvar «v64»],
         App Opapp [App Opapp [Var (Short «ag32_enc_loc»); Var (Short «v65»)]; Var (Short «v64»)])]) -/
def ag32_enc_v : v :=
  Closure (merge_env ag32Prog_env_36 init_env) (implode (lit "v66"))
    (Mat (Ident («namespace».Short (implode (lit "v66"))))
      [(Pcon (some («namespace».Short (implode (lit "Inst")))) [Pvar (implode (lit "v54"))],
          Mat (Ident («namespace».Short (implode (lit "v54"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                App Opapp
                  [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                    Con (some («namespace».Short (implode (lit "Normal"))))
                      [Con none
                          [Con (some («namespace».Short (implode (lit "For")))) [],
                            Con none
                              [Lit (Word8 (n2w 0)),
                                Con none
                                  [Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 0))],
                                    Con (some («namespace».Short (implode (lit "Imm")))) [Lit (Word8 (n2w 0))]]]]]]),
              (Pcon (some («namespace».Short (implode (lit "Const_1"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ag32_enc_const"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Arith")))) [Pvar (implode (lit "v47"))],
                Mat (Ident («namespace».Short (implode (lit "v47"))))
                  [(Pcon (some («namespace».Short (implode (lit "Binop"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6")),
                          Pvar (implode (lit "v5"))],
                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v3"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                                Con (some («namespace».Short (implode (lit "Normal"))))
                                  [Con none
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "ag32_bop"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Con none
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v7")))],
                                                Lit (Word8 (n2w 2))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Reg"))))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v6")))],
                                                        Lit (Word8 (n2w 2))]],
                                                Con (some («namespace».Short (implode (lit "Reg"))))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (Word8 (n2w 2))]]]]]]]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v4"))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "ag32_enc_binop_imm"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v4")))])]),
                    (Pcon (some («namespace».Short (implode (lit "Shift_1"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                          Pvar (implode (lit "v11"))],
                      Mat (Ident («namespace».Short (implode (lit "v11"))))
                        [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v9"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                                Con (some («namespace».Short (implode (lit "Shift"))))
                                  [Con none
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "ag32_sh"))),
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Con none
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v13")))],
                                                Lit (Word8 (n2w 2))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Reg"))))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v12")))],
                                                        Lit (Word8 (n2w 2))]],
                                                Con (some («namespace».Short (implode (lit "Reg"))))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v9")))],
                                                        Lit (Word8 (n2w 2))]]]]]]]),
                          (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v10"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                                Con (some («namespace».Short (implode (lit "Shift"))))
                                  [Con none
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "ag32_sh"))),
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Con none
                                          [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                              [App (FromTo IntT (WordT W8))
                                                  [Ident («namespace».Short (implode (lit "v13")))],
                                                Lit (Word8 (n2w 2))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "Reg"))))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [Ident («namespace».Short (implode (lit "v12")))],
                                                        Lit (Word8 (n2w 2))]],
                                                Con (some («namespace».Short (implode (lit "Imm"))))
                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                      [App (FromTo IntT (WordT W8))
                                                          [App (FromTo (WordT W64) IntT)
                                                              [App (ast.Arith (ast.Shift Lsr) (WordT W64))
                                                                  [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                                                      [App (FromTo IntT (WordT W64))
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v10")))],
                                                                        Lit (Word64 (n2w 32))],
                                                                    Lit (Word64 (n2w 32))]]],
                                                        Lit (Word8 (n2w 2))]]]]]]])]),
                    (Pcon (some («namespace».Short (implode (lit "Div_1"))))
                        [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                          Con (some («namespace».Short (implode (lit "Reservedinstr")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Longmul"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                          Pvar (implode (lit "v18"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Normal"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Fmulhu")))) [],
                                      Con none
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v21")))],
                                              Lit (Word8 (n2w 2))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Reg"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v19")))],
                                                      Lit (Word8 (n2w 2))]],
                                              Con (some («namespace».Short (implode (lit "Reg"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v18")))],
                                                      Lit (Word8 (n2w 2))]]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Normal"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Fmul")))) [],
                                          Con none
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v20")))],
                                                  Lit (Word8 (n2w 2))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v19")))],
                                                          Lit (Word8 (n2w 2))]],
                                                  Con (some («namespace».Short (implode (lit "Reg"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v18")))],
                                                          Lit (Word8 (n2w 2))]]]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                    (Pcon (some («namespace».Short (implode (lit "Longdiv"))))
                        [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                          Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                          Con (some («namespace».Short (implode (lit "Reservedinstr")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Addcarry"))))
                        [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                          Pvar (implode (lit "v27"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Normal"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                                      Con none
                                        [Lit (Word8 (n2w 252)),
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Imm"))))
                                                [App (ast.Arith ast.Sub (WordT W8))
                                                    [Lit (Word8 (n2w 0)), Lit (Word8 (n2w 4))]],
                                              Con (some («namespace».Short (implode (lit "Reg"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v27")))],
                                                      Lit (Word8 (n2w 2))]]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Normal"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Faddwithcarry")))) [],
                                          Con none
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v30")))],
                                                  Lit (Word8 (n2w 2))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Reg"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v29")))],
                                                          Lit (Word8 (n2w 2))]],
                                                  Con (some («namespace».Short (implode (lit "Reg"))))
                                                    [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                        [App (FromTo IntT (WordT W8))
                                                            [Ident («namespace».Short (implode (lit "v28")))],
                                                          Lit (Word8 (n2w 2))]]]]]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con (some («namespace».Short (implode (lit "Normal"))))
                                        [Con none
                                            [Con (some («namespace».Short (implode (lit "Fcarry")))) [],
                                              Con none
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v27")))],
                                                      Lit (Word8 (n2w 2))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "Imm"))))
                                                        [Lit (Word8 (n2w 0))],
                                                      Con (some («namespace».Short (implode (lit "Imm"))))
                                                        [Lit (Word8 (n2w 0))]]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                    (Pcon (some («namespace».Short (implode (lit "Addoverflow"))))
                        [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                          Pvar (implode (lit "v31"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Normal"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                                      Con none
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v34")))],
                                              Lit (Word8 (n2w 2))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Reg"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v33")))],
                                                      Lit (Word8 (n2w 2))]],
                                              Con (some («namespace».Short (implode (lit "Reg"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v32")))],
                                                      Lit (Word8 (n2w 2))]]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Normal"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Foverflow")))) [],
                                          Con none
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v31")))],
                                                  Lit (Word8 (n2w 2))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Imm"))))
                                                    [Lit (Word8 (n2w 0))],
                                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                                    [Lit (Word8 (n2w 0))]]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                    (Pcon (some («namespace».Short (implode (lit "Suboverflow"))))
                        [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                          Pvar (implode (lit "v35"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con (some («namespace».Short (implode (lit "Normal"))))
                                [Con none
                                    [Con (some («namespace».Short (implode (lit "Fsub")))) [],
                                      Con none
                                        [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                            [App (FromTo IntT (WordT W8))
                                                [Ident («namespace».Short (implode (lit "v38")))],
                                              Lit (Word8 (n2w 2))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Reg"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v37")))],
                                                      Lit (Word8 (n2w 2))]],
                                              Con (some («namespace».Short (implode (lit "Reg"))))
                                                [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                    [App (FromTo IntT (WordT W8))
                                                        [Ident («namespace».Short (implode (lit "v36")))],
                                                      Lit (Word8 (n2w 2))]]]]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con (some («namespace».Short (implode (lit "Normal"))))
                                    [Con none
                                        [Con (some («namespace».Short (implode (lit "Foverflow")))) [],
                                          Con none
                                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                                [App (FromTo IntT (WordT W8))
                                                    [Ident («namespace».Short (implode (lit "v35")))],
                                                  Lit (Word8 (n2w 2))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "Imm"))))
                                                    [Lit (Word8 (n2w 0))],
                                                  Con (some («namespace».Short (implode (lit "Imm"))))
                                                    [Lit (Word8 (n2w 0))]]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                    (Pcon (some («namespace».Short (implode (lit "Imul"))))
                        [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                          Pvar (implode (lit "v39"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                          Con (some («namespace».Short (implode (lit "Reservedinstr")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Idiv"))))
                        [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")), Pvar (implode (lit "v44")),
                          Pvar (implode (lit "v43"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                          Con (some («namespace».Short (implode (lit "Reservedinstr")))) []])]),
              (Pcon (some («namespace».Short (implode (lit "Mem"))))
                  [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                Mat (Ident («namespace».Short (implode (lit "v50"))))
                  [(Pcon (some («namespace».Short (implode (lit "Addr"))))
                        [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                      Mat (Ident («namespace».Short (implode (lit "v52"))))
                        [(Pcon (some («namespace».Short (implode (lit "Load")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_load8"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Load32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_load"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store8")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_store8"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store16")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))]),
                          (Pcon (some («namespace».Short (implode (lit "Store32")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "ag32_enc_mem_store"))),
                                        Ident («namespace».Short (implode (lit "v51")))],
                                    Ident («namespace».Short (implode (lit "v49")))],
                                Ident («namespace».Short (implode (lit "v48")))])])]),
              (Pcon (some («namespace».Short (implode (lit "Fp")))) [Pvar (implode (lit "v53"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "ag32_encode1"))),
                    Con (some («namespace».Short (implode (lit "Reservedinstr")))) []])]),
        (Pcon (some («namespace».Short (implode (lit "Jump_1")))) [Pvar (implode (lit "v55"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ag32_jump_constant"))),
                      Con none
                        [Lit (Word8 (n2w 252)),
                          Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v55")))],
                                  Lit (Word64 (n2w 32))],
                              App (Test (Compare Leq) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Jump"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [Lit (Word8 (n2w 252)),
                                  Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Jumpcmp"))))
            [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")), Pvar (implode (lit "v59")),
              Pvar (implode (lit "v58"))],
          Mat (Ident («namespace».Short (implode (lit "v59"))))
            [(Pcon (some («namespace».Short (implode (lit "Reg_1")))) [Pvar (implode (lit "v56"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "ag32_enc_jumpcmp_reg"))),
                                Ident («namespace».Short (implode (lit "v61")))],
                            Ident («namespace».Short (implode (lit "v60")))],
                        Ident («namespace».Short (implode (lit "v56")))],
                    Ident («namespace».Short (implode (lit "v58")))]),
              (Pcon (some («namespace».Short (implode (lit "Imm_1")))) [Pvar (implode (lit "v57"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "ag32_enc_jumpcmp_imm"))),
                                Ident («namespace».Short (implode (lit "v61")))],
                            Ident («namespace».Short (implode (lit "v60")))],
                        Ident («namespace».Short (implode (lit "v57")))],
                    Ident («namespace».Short (implode (lit "v58")))])]),
        (Pcon (some («namespace».Short (implode (lit "Call")))) [Pvar (implode (lit "v62"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode"))),
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ag32_jump_constant"))),
                      Con none
                        [Lit (Word8 (n2w 252)),
                          Con none
                            [App (ast.Arith (ast.Shift Lsl) (WordT W64))
                                [App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v62")))],
                                  Lit (Word64 (n2w 32))],
                              App (Test (Compare Leq) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Short (implode (lit "Jump"))))
                        [Con none
                            [Con (some («namespace».Short (implode (lit "Fadd")))) [],
                              Con none
                                [Lit (Word8 (n2w 0)),
                                  Con (some («namespace».Short (implode (lit "Reg")))) [Lit (Word8 (n2w 252))]]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]),
        (Pcon (some («namespace».Short (implode (lit "Jumpreg")))) [Pvar (implode (lit "v63"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "ag32_encode1"))),
              Con (some («namespace».Short (implode (lit "Jump"))))
                [Con none
                    [Con (some («namespace».Short (implode (lit "Fsnd")))) [],
                      Con none
                        [Lit (Word8 (n2w 252)),
                          Con (some («namespace».Short (implode (lit "Reg"))))
                            [App (ast.Arith (ast.Shift Lsl) (WordT W8))
                                [App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v63")))],
                                  Lit (Word8 (n2w 2))]]]]]]),
        (Pcon (some («namespace».Short (implode (lit "Loc")))) [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "ag32_enc_loc"))),
                  Ident («namespace».Short (implode (lit "v65")))],
              Ident («namespace».Short (implode (lit "v64")))])])

/- HOL4: ag32Prog_env_37 = write «ag32_enc» ag32_enc_v ag32Prog_env_36 -/
def ag32Prog_env_37 : sem_env v := write (implode (lit "ag32_enc")) ag32_enc_v ag32Prog_env_36

/- HOL4: ag32Prog_env_38 =
  write_cons «X86_64» (0,TypeStamp «X86_64» 68 5)
    (write_cons «Ag32» (0,TypeStamp «Ag32» 68 4)
       (write_cons «Risc_v» (0,TypeStamp «Risc_v» 68 3)
          (write_cons «Mips» (0,TypeStamp «Mips» 68 2)
             (write_cons «Armv8» (0,TypeStamp «Armv8» 68 1)
                (write_cons «Armv7» (0,TypeStamp «Armv7» 68 0) ag32Prog_env_37))))) -/
def ag32Prog_env_38 : sem_env v :=
  write_cons (implode (lit "X86_64")) (0, TypeStamp (implode (lit "X86_64")) 68 5)
    (write_cons (implode (lit "Ag32")) (0, TypeStamp (implode (lit "Ag32")) 68 4)
      (write_cons (implode (lit "Risc_v")) (0, TypeStamp (implode (lit "Risc_v")) 68 3)
        (write_cons (implode (lit "Mips")) (0, TypeStamp (implode (lit "Mips")) 68 2)
          (write_cons (implode (lit "Armv8")) (0, TypeStamp (implode (lit "Armv8")) 68 1)
            (write_cons (implode (lit "Armv7")) (0, TypeStamp (implode (lit "Armv7")) 68 0) ag32Prog_env_37)))))

/- HOL4: ag32Prog_env_39 = write_cons «Recordtypeasm_config» (16,TypeStamp «Recordtypeasm_config» 69 0) ag32Prog_env_38 -/
def ag32Prog_env_39 : sem_env v :=
  write_cons (implode (lit "Recordtypeasm_config")) (16, TypeStamp (implode (lit "Recordtypeasm_config")) 69 0)
    ag32Prog_env_38

/- HOL4: recordtypeasm_configseldefisa_v =
  Closure (merge_env ag32Prog_env_39 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v16»))]) -/
def recordtypeasm_configseldefisa_v : v :=
  Closure (merge_env ag32Prog_env_39 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v16"))))])

/- HOL4: ag32Prog_env_40 = write «recordtypeasm_configseldefisa» recordtypeasm_configseldefisa_v ag32Prog_env_39 -/
def ag32Prog_env_40 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefisa")) recordtypeasm_configseldefisa_v ag32Prog_env_39

/- HOL4: recordtypeasm_configseldefencode_v =
  Closure (merge_env ag32Prog_env_40 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v15»))]) -/
def recordtypeasm_configseldefencode_v : v :=
  Closure (merge_env ag32Prog_env_40 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v15"))))])

/- HOL4: ag32Prog_env_41 = write «recordtypeasm_configseldefencode» recordtypeasm_configseldefencode_v ag32Prog_env_40 -/
def ag32Prog_env_41 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefencode")) recordtypeasm_configseldefencode_v ag32Prog_env_40

/- HOL4: recordtypeasm_configseldefbig_endian_v =
  Closure (merge_env ag32Prog_env_41 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v14»))]) -/
def recordtypeasm_configseldefbig_endian_v : v :=
  Closure (merge_env ag32Prog_env_41 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v14"))))])

/- HOL4: ag32Prog_env_42 =
  write «recordtypeasm_configseldefbig_endian» recordtypeasm_configseldefbig_endian_v ag32Prog_env_41 -/
def ag32Prog_env_42 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefbig_endian")) recordtypeasm_configseldefbig_endian_v ag32Prog_env_41

/- HOL4: recordtypeasm_configseldefcode_alignment_v =
  Closure (merge_env ag32Prog_env_42 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v13»))]) -/
def recordtypeasm_configseldefcode_alignment_v : v :=
  Closure (merge_env ag32Prog_env_42 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v13"))))])

/- HOL4: ag32Prog_env_43 =
  write «recordtypeasm_configseldefcode_alignment» recordtypeasm_configseldefcode_alignment_v ag32Prog_env_42 -/
def ag32Prog_env_43 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefcode_alignment")) recordtypeasm_configseldefcode_alignment_v
    ag32Prog_env_42

/- HOL4: recordtypeasm_configseldeflink_reg_v =
  Closure (merge_env ag32Prog_env_43 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v12»))]) -/
def recordtypeasm_configseldeflink_reg_v : v :=
  Closure (merge_env ag32Prog_env_43 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v12"))))])

/- HOL4: ag32Prog_env_44 =
  write «recordtypeasm_configseldeflink_reg» recordtypeasm_configseldeflink_reg_v ag32Prog_env_43 -/
def ag32Prog_env_44 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldeflink_reg")) recordtypeasm_configseldeflink_reg_v ag32Prog_env_43

/- HOL4: recordtypeasm_configseldefavoid_regs_v =
  Closure (merge_env ag32Prog_env_44 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v11»))]) -/
def recordtypeasm_configseldefavoid_regs_v : v :=
  Closure (merge_env ag32Prog_env_44 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v11"))))])

/- HOL4: ag32Prog_env_45 =
  write «recordtypeasm_configseldefavoid_regs» recordtypeasm_configseldefavoid_regs_v ag32Prog_env_44 -/
def ag32Prog_env_45 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefavoid_regs")) recordtypeasm_configseldefavoid_regs_v ag32Prog_env_44

/- HOL4: recordtypeasm_configseldefreg_count_v =
  Closure (merge_env ag32Prog_env_45 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v10»))]) -/
def recordtypeasm_configseldefreg_count_v : v :=
  Closure (merge_env ag32Prog_env_45 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v10"))))])

/- HOL4: ag32Prog_env_46 =
  write «recordtypeasm_configseldefreg_count» recordtypeasm_configseldefreg_count_v ag32Prog_env_45 -/
def ag32Prog_env_46 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefreg_count")) recordtypeasm_configseldefreg_count_v ag32Prog_env_45

/- HOL4: recordtypeasm_configseldeffp_reg_count_v =
  Closure (merge_env ag32Prog_env_46 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v9»))]) -/
def recordtypeasm_configseldeffp_reg_count_v : v :=
  Closure (merge_env ag32Prog_env_46 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v9"))))])

/- HOL4: ag32Prog_env_47 =
  write «recordtypeasm_configseldeffp_reg_count» recordtypeasm_configseldeffp_reg_count_v ag32Prog_env_46 -/
def ag32Prog_env_47 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldeffp_reg_count")) recordtypeasm_configseldeffp_reg_count_v
    ag32Prog_env_46

/- HOL4: recordtypeasm_configseldeftwo_reg_arith_v =
  Closure (merge_env ag32Prog_env_47 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v8»))]) -/
def recordtypeasm_configseldeftwo_reg_arith_v : v :=
  Closure (merge_env ag32Prog_env_47 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v8"))))])

/- HOL4: ag32Prog_env_48 =
  write «recordtypeasm_configseldeftwo_reg_arith» recordtypeasm_configseldeftwo_reg_arith_v ag32Prog_env_47 -/
def ag32Prog_env_48 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldeftwo_reg_arith")) recordtypeasm_configseldeftwo_reg_arith_v
    ag32Prog_env_47

/- HOL4: recordtypeasm_configseldefvalid_imm_v =
  Closure (merge_env ag32Prog_env_48 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v7»))]) -/
def recordtypeasm_configseldefvalid_imm_v : v :=
  Closure (merge_env ag32Prog_env_48 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: ag32Prog_env_49 =
  write «recordtypeasm_configseldefvalid_imm» recordtypeasm_configseldefvalid_imm_v ag32Prog_env_48 -/
def ag32Prog_env_49 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefvalid_imm")) recordtypeasm_configseldefvalid_imm_v ag32Prog_env_48

/- HOL4: recordtypeasm_configseldefaddr_offset_v =
  Closure (merge_env ag32Prog_env_49 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def recordtypeasm_configseldefaddr_offset_v : v :=
  Closure (merge_env ag32Prog_env_49 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: ag32Prog_env_50 =
  write «recordtypeasm_configseldefaddr_offset» recordtypeasm_configseldefaddr_offset_v ag32Prog_env_49 -/
def ag32Prog_env_50 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefaddr_offset")) recordtypeasm_configseldefaddr_offset_v ag32Prog_env_49

/- HOL4: recordtypeasm_configseldefhw_offset_v =
  Closure (merge_env ag32Prog_env_50 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def recordtypeasm_configseldefhw_offset_v : v :=
  Closure (merge_env ag32Prog_env_50 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: ag32Prog_env_51 =
  write «recordtypeasm_configseldefhw_offset» recordtypeasm_configseldefhw_offset_v ag32Prog_env_50 -/
def ag32Prog_env_51 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefhw_offset")) recordtypeasm_configseldefhw_offset_v ag32Prog_env_50

/- HOL4: recordtypeasm_configseldefbyte_offset_v =
  Closure (merge_env ag32Prog_env_51 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def recordtypeasm_configseldefbyte_offset_v : v :=
  Closure (merge_env ag32Prog_env_51 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: ag32Prog_env_52 =
  write «recordtypeasm_configseldefbyte_offset» recordtypeasm_configseldefbyte_offset_v ag32Prog_env_51 -/
def ag32Prog_env_52 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefbyte_offset")) recordtypeasm_configseldefbyte_offset_v ag32Prog_env_51

/- HOL4: recordtypeasm_configseldefjump_offset_v =
  Closure (merge_env ag32Prog_env_52 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypeasm_configseldefjump_offset_v : v :=
  Closure (merge_env ag32Prog_env_52 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: ag32Prog_env_53 =
  write «recordtypeasm_configseldefjump_offset» recordtypeasm_configseldefjump_offset_v ag32Prog_env_52 -/
def ag32Prog_env_53 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefjump_offset")) recordtypeasm_configseldefjump_offset_v ag32Prog_env_52

/- HOL4: recordtypeasm_configseldefcjump_offset_v =
  Closure (merge_env ag32Prog_env_53 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypeasm_configseldefcjump_offset_v : v :=
  Closure (merge_env ag32Prog_env_53 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: ag32Prog_env_54 =
  write «recordtypeasm_configseldefcjump_offset» recordtypeasm_configseldefcjump_offset_v ag32Prog_env_53 -/
def ag32Prog_env_54 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefcjump_offset")) recordtypeasm_configseldefcjump_offset_v
    ag32Prog_env_53

/- HOL4: recordtypeasm_configseldefloc_offset_v =
  Closure (merge_env ag32Prog_env_54 init_env) «v17»
    (Mat (Var (Short «v17»))
       [(Pcon (SOME (Short «Recordtypeasm_config»))
           [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
            Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeasm_configseldefloc_offset_v : v :=
  Closure (merge_env ag32Prog_env_54 init_env) (implode (lit "v17"))
    (Mat (Ident («namespace».Short (implode (lit "v17"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
              Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
              Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
              Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
              Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
              Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: ag32Prog_env_55 =
  write «recordtypeasm_configseldefloc_offset» recordtypeasm_configseldefloc_offset_v ag32Prog_env_54 -/
def ag32Prog_env_55 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefloc_offset")) recordtypeasm_configseldefloc_offset_v ag32Prog_env_54

/- HOL4: recordtypeasm_configseldefisa_fupd_v =
  Closure (merge_env ag32Prog_env_55 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [App Opapp [Var (Short «v17»); Var (Short «v16»)]; Var (Short «v15»); Var (Short «v14»);
               Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefisa_fupd_v : v :=
  Closure (merge_env ag32Prog_env_55 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v16")))],
                Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14"))),
                Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_56 =
  write «recordtypeasm_configseldefisa_fupd» recordtypeasm_configseldefisa_fupd_v ag32Prog_env_55 -/
def ag32Prog_env_56 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefisa_fupd")) recordtypeasm_configseldefisa_fupd_v ag32Prog_env_55

/- HOL4: recordtypeasm_configseldefencode_fupd_v =
  Closure (merge_env ag32Prog_env_56 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); App Opapp [Var (Short «v17»); Var (Short «v15»)]; Var (Short «v14»);
               Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefencode_fupd_v : v :=
  Closure (merge_env ag32Prog_env_56 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v15")))],
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_57 =
  write «recordtypeasm_configseldefencode_fupd» recordtypeasm_configseldefencode_fupd_v ag32Prog_env_56 -/
def ag32Prog_env_57 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefencode_fupd")) recordtypeasm_configseldefencode_fupd_v ag32Prog_env_56

/- HOL4: recordtypeasm_configseldefbig_endian_fupd_v =
  Closure (merge_env ag32Prog_env_57 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); App Opapp [Var (Short «v17»); Var (Short «v14»)];
               Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefbig_endian_fupd_v : v :=
  Closure (merge_env ag32Prog_env_57 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v14")))],
                Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_58 =
  write «recordtypeasm_configseldefbig_endian_fupd» recordtypeasm_configseldefbig_endian_fupd_v ag32Prog_env_57 -/
def ag32Prog_env_58 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefbig_endian_fupd")) recordtypeasm_configseldefbig_endian_fupd_v
    ag32Prog_env_57

/- HOL4: recordtypeasm_configseldefcode_alignment_fupd_v =
  Closure (merge_env ag32Prog_env_58 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»);
               App Opapp [Var (Short «v17»); Var (Short «v13»)]; Var (Short «v12»); Var (Short «v11»);
               Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Var (Short «v6»);
               Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefcode_alignment_fupd_v : v :=
  Closure (merge_env ag32Prog_env_58 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v13")))],
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_59 =
  write «recordtypeasm_configseldefcode_alignment_fupd» recordtypeasm_configseldefcode_alignment_fupd_v
    ag32Prog_env_58 -/
def ag32Prog_env_59 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefcode_alignment_fupd")) recordtypeasm_configseldefcode_alignment_fupd_v
    ag32Prog_env_58

/- HOL4: recordtypeasm_configseldeflink_reg_fupd_v =
  Closure (merge_env ag32Prog_env_59 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»);
               App Opapp [Var (Short «v17»); Var (Short «v12»)]; Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldeflink_reg_fupd_v : v :=
  Closure (merge_env ag32Prog_env_59 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v12")))],
                Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_60 =
  write «recordtypeasm_configseldeflink_reg_fupd» recordtypeasm_configseldeflink_reg_fupd_v ag32Prog_env_59 -/
def ag32Prog_env_60 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldeflink_reg_fupd")) recordtypeasm_configseldeflink_reg_fupd_v
    ag32Prog_env_59

/- HOL4: recordtypeasm_configseldefavoid_regs_fupd_v =
  Closure (merge_env ag32Prog_env_60 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               App Opapp [Var (Short «v17»); Var (Short «v11»)]; Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefavoid_regs_fupd_v : v :=
  Closure (merge_env ag32Prog_env_60 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v11")))],
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_61 =
  write «recordtypeasm_configseldefavoid_regs_fupd» recordtypeasm_configseldefavoid_regs_fupd_v ag32Prog_env_60 -/
def ag32Prog_env_61 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefavoid_regs_fupd")) recordtypeasm_configseldefavoid_regs_fupd_v
    ag32Prog_env_60

/- HOL4: recordtypeasm_configseldefreg_count_fupd_v =
  Closure (merge_env ag32Prog_env_61 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); App Opapp [Var (Short «v17»); Var (Short «v10»)]; Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefreg_count_fupd_v : v :=
  Closure (merge_env ag32Prog_env_61 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_62 =
  write «recordtypeasm_configseldefreg_count_fupd» recordtypeasm_configseldefreg_count_fupd_v ag32Prog_env_61 -/
def ag32Prog_env_62 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefreg_count_fupd")) recordtypeasm_configseldefreg_count_fupd_v
    ag32Prog_env_61

/- HOL4: recordtypeasm_configseldeffp_reg_count_fupd_v =
  Closure (merge_env ag32Prog_env_62 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); App Opapp [Var (Short «v17»); Var (Short «v9»)]; Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldeffp_reg_count_fupd_v : v :=
  Closure (merge_env ag32Prog_env_62 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_63 =
  write «recordtypeasm_configseldeffp_reg_count_fupd» recordtypeasm_configseldeffp_reg_count_fupd_v ag32Prog_env_62 -/
def ag32Prog_env_63 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldeffp_reg_count_fupd")) recordtypeasm_configseldeffp_reg_count_fupd_v
    ag32Prog_env_62

/- HOL4: recordtypeasm_configseldeftwo_reg_arith_fupd_v =
  Closure (merge_env ag32Prog_env_63 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); App Opapp [Var (Short «v17»); Var (Short «v8»)];
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldeftwo_reg_arith_fupd_v : v :=
  Closure (merge_env ag32Prog_env_63 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_64 =
  write «recordtypeasm_configseldeftwo_reg_arith_fupd» recordtypeasm_configseldeftwo_reg_arith_fupd_v ag32Prog_env_63 -/
def ag32Prog_env_64 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldeftwo_reg_arith_fupd")) recordtypeasm_configseldeftwo_reg_arith_fupd_v
    ag32Prog_env_63

/- HOL4: recordtypeasm_configseldefvalid_imm_fupd_v =
  Closure (merge_env ag32Prog_env_64 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               App Opapp [Var (Short «v17»); Var (Short «v7»)]; Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefvalid_imm_fupd_v : v :=
  Closure (merge_env ag32Prog_env_64 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_65 =
  write «recordtypeasm_configseldefvalid_imm_fupd» recordtypeasm_configseldefvalid_imm_fupd_v ag32Prog_env_64 -/
def ag32Prog_env_65 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefvalid_imm_fupd")) recordtypeasm_configseldefvalid_imm_fupd_v
    ag32Prog_env_64

/- HOL4: recordtypeasm_configseldefaddr_offset_fupd_v =
  Closure (merge_env ag32Prog_env_65 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               App Opapp [Var (Short «v17»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefaddr_offset_fupd_v : v :=
  Closure (merge_env ag32Prog_env_65 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_66 =
  write «recordtypeasm_configseldefaddr_offset_fupd» recordtypeasm_configseldefaddr_offset_fupd_v ag32Prog_env_65 -/
def ag32Prog_env_66 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefaddr_offset_fupd")) recordtypeasm_configseldefaddr_offset_fupd_v
    ag32Prog_env_65

/- HOL4: recordtypeasm_configseldefhw_offset_fupd_v =
  Closure (merge_env ag32Prog_env_66 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); App Opapp [Var (Short «v17»); Var (Short «v5»)]; Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefhw_offset_fupd_v : v :=
  Closure (merge_env ag32Prog_env_66 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_67 =
  write «recordtypeasm_configseldefhw_offset_fupd» recordtypeasm_configseldefhw_offset_fupd_v ag32Prog_env_66 -/
def ag32Prog_env_67 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefhw_offset_fupd")) recordtypeasm_configseldefhw_offset_fupd_v
    ag32Prog_env_66

/- HOL4: recordtypeasm_configseldefbyte_offset_fupd_v =
  Closure (merge_env ag32Prog_env_67 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v17»); Var (Short «v4»)]; Var (Short «v3»);
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefbyte_offset_fupd_v : v :=
  Closure (merge_env ag32Prog_env_67 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_68 =
  write «recordtypeasm_configseldefbyte_offset_fupd» recordtypeasm_configseldefbyte_offset_fupd_v ag32Prog_env_67 -/
def ag32Prog_env_68 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefbyte_offset_fupd")) recordtypeasm_configseldefbyte_offset_fupd_v
    ag32Prog_env_67

/- HOL4: recordtypeasm_configseldefjump_offset_fupd_v =
  Closure (merge_env ag32Prog_env_68 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); App Opapp [Var (Short «v17»); Var (Short «v3»)];
               Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeasm_configseldefjump_offset_fupd_v : v :=
  Closure (merge_env ag32Prog_env_68 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_69 =
  write «recordtypeasm_configseldefjump_offset_fupd» recordtypeasm_configseldefjump_offset_fupd_v ag32Prog_env_68 -/
def ag32Prog_env_69 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefjump_offset_fupd")) recordtypeasm_configseldefjump_offset_fupd_v
    ag32Prog_env_68

/- HOL4: recordtypeasm_configseldefcjump_offset_fupd_v =
  Closure (merge_env ag32Prog_env_69 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v17»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypeasm_configseldefcjump_offset_fupd_v : v :=
  Closure (merge_env ag32Prog_env_69 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: ag32Prog_env_70 =
  write «recordtypeasm_configseldefcjump_offset_fupd» recordtypeasm_configseldefcjump_offset_fupd_v ag32Prog_env_69 -/
def ag32Prog_env_70 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefcjump_offset_fupd")) recordtypeasm_configseldefcjump_offset_fupd_v
    ag32Prog_env_69

/- HOL4: recordtypeasm_configseldefloc_offset_fupd_v =
  Closure (merge_env ag32Prog_env_70 init_env) «v17»
    (Fun «v18»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Short «Recordtypeasm_config»))
              [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»;
               Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeasm_config»))
              [Var (Short «v16»); Var (Short «v15»); Var (Short «v14»); Var (Short «v13»); Var (Short «v12»);
               Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
               Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»); Var (Short «v2»);
               App Opapp [Var (Short «v17»); Var (Short «v1»)]])])) -/
def recordtypeasm_configseldefloc_offset_fupd_v : v :=
  Closure (merge_env ag32Prog_env_70 init_env) (implode (lit "v17"))
    (Fun (implode (lit "v18"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5")),
                Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15"))),
                Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v17"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: ag32Prog_env_71 =
  write «recordtypeasm_configseldefloc_offset_fupd» recordtypeasm_configseldefloc_offset_fupd_v ag32Prog_env_70 -/
def ag32Prog_env_71 : sem_env v :=
  write (implode (lit "recordtypeasm_configseldefloc_offset_fupd")) recordtypeasm_configseldefloc_offset_fupd_v
    ag32Prog_env_70

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def ag32_config_v : v := (HOL.Aux.specPick fun x => ASM_ASM_CONFIG_TYPE ag32_config x ∧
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
          (merge_env ag32Prog_env_71 init_env)
          (Con (some («namespace».Short (implode (lit "Recordtypeasm_config"))))
            [Con (some («namespace».Short (implode (lit "Ag32")))) [],
              Ident («namespace».Short (implode (lit "ag32_enc"))),
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Lit (IntLit (int_of_num 2)),
              Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 0))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Lit (IntLit (int_of_num 63)), Con (some («namespace».Short (implode (lit "[]")))) []],
              Lit (IntLit (int_of_num 64)), Lit (IntLit (int_of_num 0)),
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
              Fun (implode (lit "v2"))
                (Fun (implode (lit "v1"))
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "sum_isl"))),
                        Ident («namespace».Short (implode (lit "v2")))])
                    (Log Andalso
                      (App (Test (Compare Leq) IntT)
                        [Lit (IntLit (-int_of_num 8388607)), Ident («namespace».Short (implode (lit "v1")))])
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8388607))]))
                    (Log Andalso
                      (App (Test (Compare Leq) IntT)
                        [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v1")))])
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 32))])))),
              Con none [Lit (IntLit (-int_of_num 8388607)), Lit (IntLit (int_of_num 8388607))],
              Con none [Lit (IntLit (-int_of_num 8388607)), Lit (IntLit (int_of_num 8388607))],
              Con none [Lit (IntLit (-int_of_num 32)), Lit (IntLit (int_of_num 31))],
              Con none [Lit (IntLit (-int_of_num 2147483643)), Lit (IntLit (int_of_num 2147483647))],
              Con none [Lit (IntLit (-int_of_num 2147483643)), Lit (IntLit (int_of_num 2147483647))],
              Con none [Lit (IntLit (-int_of_num 2147483643)), Lit (IntLit (int_of_num 2147483647))]])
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
              [Con (some («namespace».Short (implode (lit "Ag32")))) [],
                Ident («namespace».Short (implode (lit "ag32_enc"))),
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Lit (IntLit (int_of_num 2)),
                Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (IntLit (int_of_num 63)), Con (some («namespace».Short (implode (lit "[]")))) []],
                Lit (IntLit (int_of_num 64)), Lit (IntLit (int_of_num 0)),
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                Fun (implode (lit "v2"))
                  (Fun (implode (lit "v1"))
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "sum_isl"))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      (Log Andalso
                        (App (Test (Compare Leq) IntT)
                          [Lit (IntLit (-int_of_num 8388607)), Ident («namespace».Short (implode (lit "v1")))])
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8388607))]))
                      (Log Andalso
                        (App (Test (Compare Leq) IntT)
                          [Lit (IntLit (-int_of_num 32)), Ident («namespace».Short (implode (lit "v1")))])
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 32))])))),
                Con none [Lit (IntLit (-int_of_num 8388607)), Lit (IntLit (int_of_num 8388607))],
                Con none [Lit (IntLit (-int_of_num 8388607)), Lit (IntLit (int_of_num 8388607))],
                Con none [Lit (IntLit (-int_of_num 32)), Lit (IntLit (int_of_num 31))],
                Con none [Lit (IntLit (-int_of_num 2147483643)), Lit (IntLit (int_of_num 2147483647))],
                Con none [Lit (IntLit (-int_of_num 2147483643)), Lit (IntLit (int_of_num 2147483647))],
                Con none [Lit (IntLit (-int_of_num 2147483643)), Lit (IntLit (int_of_num 2147483647))]]) →
          refs' = [])).val

/- HOL4: ag32Prog_env_72 = write «ag32_config» ag32_config_v ag32Prog_env_71 -/
def ag32Prog_env_72 : sem_env v := write (implode (lit "ag32_config")) ag32_config_v ag32Prog_env_71

/- HOL4: (∀v. AG32_SHIFTT_TYPE shiftLL v ⇔ v = Conv (SOME (TypeStamp «Shiftll» 57 0)) []) ∧
  (∀v. AG32_SHIFTT_TYPE shiftLR v ⇔ v = Conv (SOME (TypeStamp «Shiftlr» 57 1)) []) ∧
  (∀v. AG32_SHIFTT_TYPE shiftAR v ⇔ v = Conv (SOME (TypeStamp «Shiftar» 57 2)) []) ∧
  ∀v. AG32_SHIFTT_TYPE shiftRor v ⇔ v = Conv (SOME (TypeStamp «Shiftror» 57 3)) [] -/
def AG32_SHIFTT_TYPE : shiftT → semanticPrimitives.v → Prop
  | shiftT.shiftLL, v => v = Conv (some (TypeStamp (implode (lit "Shiftll")) 57 0)) []
  | shiftT.shiftLR, v => v = Conv (some (TypeStamp (implode (lit "Shiftlr")) 57 1)) []
  | shiftT.shiftAR, v => v = Conv (some (TypeStamp (implode (lit "Shiftar")) 57 2)) []
  | shiftT.shiftRor, v => v = Conv (some (TypeStamp (implode (lit "Shiftror")) 57 3)) []

/- HOL4: (∀x_1_x1_1_ v.
     AG32_REG_IMMT_TYPE (Imm x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Imm» 55 0)) [v2_1] ∧ WORD x_1_x1_1_ v2_1) ∧
  ∀x_2_x2_1_ v.
    AG32_REG_IMMT_TYPE (Reg x_2_x2_1_) v ⇔ ∃v1_1. v = Conv (SOME (TypeStamp «Reg» 55 1)) [v1_1] ∧ WORD x_2_x2_1_ v1_1 -/
def AG32_REG_IMMT_TYPE : reg_immT → semanticPrimitives.v → Prop
  | reg_immT.Imm x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Imm")) 55 0)) [v2_1] ∧ WORD x_1_x1_1_ v2_1
  | reg_immT.Reg x_2_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Reg")) 55 1)) [v1_1] ∧ WORD x_2_x2_1_ v1_1

/- HOL4: (∀v. AG32_FUNCT_TYPE fAdd v ⇔ v = Conv (SOME (TypeStamp «Fadd» 56 0)) []) ∧
  (∀v. AG32_FUNCT_TYPE fAddWithCarry v ⇔ v = Conv (SOME (TypeStamp «Faddwithcarry» 56 1)) []) ∧
  (∀v. AG32_FUNCT_TYPE fSub v ⇔ v = Conv (SOME (TypeStamp «Fsub» 56 2)) []) ∧
  (∀v. AG32_FUNCT_TYPE fCarry v ⇔ v = Conv (SOME (TypeStamp «Fcarry» 56 3)) []) ∧
  (∀v. AG32_FUNCT_TYPE fOverflow v ⇔ v = Conv (SOME (TypeStamp «Foverflow» 56 4)) []) ∧
  (∀v. AG32_FUNCT_TYPE fInc v ⇔ v = Conv (SOME (TypeStamp «Finc» 56 5)) []) ∧
  (∀v. AG32_FUNCT_TYPE fDec v ⇔ v = Conv (SOME (TypeStamp «Fdec» 56 6)) []) ∧
  (∀v. AG32_FUNCT_TYPE fMul v ⇔ v = Conv (SOME (TypeStamp «Fmul» 56 7)) []) ∧
  (∀v. AG32_FUNCT_TYPE fMulHU v ⇔ v = Conv (SOME (TypeStamp «Fmulhu» 56 8)) []) ∧
  (∀v. AG32_FUNCT_TYPE fAnd v ⇔ v = Conv (SOME (TypeStamp «Fand» 56 9)) []) ∧
  (∀v. AG32_FUNCT_TYPE fOr v ⇔ v = Conv (SOME (TypeStamp «For» 56 10)) []) ∧
  (∀v. AG32_FUNCT_TYPE fXor v ⇔ v = Conv (SOME (TypeStamp «Fxor» 56 11)) []) ∧
  (∀v. AG32_FUNCT_TYPE fEqual v ⇔ v = Conv (SOME (TypeStamp «Fequal» 56 12)) []) ∧
  (∀v. AG32_FUNCT_TYPE fLess v ⇔ v = Conv (SOME (TypeStamp «Fless» 56 13)) []) ∧
  (∀v. AG32_FUNCT_TYPE fLower v ⇔ v = Conv (SOME (TypeStamp «Flower» 56 14)) []) ∧
  ∀v. AG32_FUNCT_TYPE fSnd v ⇔ v = Conv (SOME (TypeStamp «Fsnd» 56 15)) [] -/
def AG32_FUNCT_TYPE : funcT → semanticPrimitives.v → Prop
  | funcT.fAdd, v => v = Conv (some (TypeStamp (implode (lit "Fadd")) 56 0)) []
  | funcT.fAddWithCarry, v => v = Conv (some (TypeStamp (implode (lit "Faddwithcarry")) 56 1)) []
  | funcT.fSub, v => v = Conv (some (TypeStamp (implode (lit "Fsub")) 56 2)) []
  | funcT.fCarry, v => v = Conv (some (TypeStamp (implode (lit "Fcarry")) 56 3)) []
  | funcT.fOverflow, v => v = Conv (some (TypeStamp (implode (lit "Foverflow")) 56 4)) []
  | funcT.fInc, v => v = Conv (some (TypeStamp (implode (lit "Finc")) 56 5)) []
  | funcT.fDec, v => v = Conv (some (TypeStamp (implode (lit "Fdec")) 56 6)) []
  | funcT.fMul, v => v = Conv (some (TypeStamp (implode (lit "Fmul")) 56 7)) []
  | funcT.fMulHU, v => v = Conv (some (TypeStamp (implode (lit "Fmulhu")) 56 8)) []
  | funcT.fAnd, v => v = Conv (some (TypeStamp (implode (lit "Fand")) 56 9)) []
  | funcT.fOr, v => v = Conv (some (TypeStamp (implode (lit "For")) 56 10)) []
  | funcT.fXor, v => v = Conv (some (TypeStamp (implode (lit "Fxor")) 56 11)) []
  | funcT.fEqual, v => v = Conv (some (TypeStamp (implode (lit "Fequal")) 56 12)) []
  | funcT.fLess, v => v = Conv (some (TypeStamp (implode (lit "Fless")) 56 13)) []
  | funcT.fLower, v => v = Conv (some (TypeStamp (implode (lit "Flower")) 56 14)) []
  | funcT.fSnd, v => v = Conv (some (TypeStamp (implode (lit "Fsnd")) 56 15)) []

/- HOL4: (∀x_1_x1_1_ v.
     AG32_INSTRUCTION_TYPE (Accelerator x_1_x1_1_) v ⇔
     ∃v16_1. v = Conv (SOME (TypeStamp «Accelerator» 58 0)) [v16_1] ∧ PAIR_TYPE WORD AG32_REG_IMMT_TYPE x_1_x1_1_ v16_1) ∧
  (∀x_2_x2_1_ v.
     AG32_INSTRUCTION_TYPE (In x_2_x2_1_) v ⇔
     ∃v15_1. v = Conv (SOME (TypeStamp «In» 58 1)) [v15_1] ∧ WORD x_2_x2_1_ v15_1) ∧
  (∀v. AG32_INSTRUCTION_TYPE Interrupt v ⇔ v = Conv (SOME (TypeStamp «Interrupt_1» 58 2)) []) ∧
  (∀x_3_x4_1_ v.
     AG32_INSTRUCTION_TYPE (Jump x_3_x4_1_) v ⇔
     ∃v13_1.
       v = Conv (SOME (TypeStamp «Jump» 58 3)) [v13_1] ∧
       PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE WORD AG32_REG_IMMT_TYPE) x_3_x4_1_ v13_1) ∧
  (∀x_4_x5_1_ v.
     AG32_INSTRUCTION_TYPE (JumpIfNotZero x_4_x5_1_) v ⇔
     ∃v12_1.
       v = Conv (SOME (TypeStamp «Jumpifnotzero» 58 4)) [v12_1] ∧
       PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE))
         x_4_x5_1_ v12_1) ∧
  (∀x_5_x6_1_ v.
     AG32_INSTRUCTION_TYPE (JumpIfZero x_5_x6_1_) v ⇔
     ∃v11_1.
       v = Conv (SOME (TypeStamp «Jumpifzero» 58 5)) [v11_1] ∧
       PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE))
         x_5_x6_1_ v11_1) ∧
  (∀x_6_x7_1_ v.
     AG32_INSTRUCTION_TYPE (LoadConstant x_6_x7_1_) v ⇔
     ∃v10_1.
       v = Conv (SOME (TypeStamp «Loadconstant» 58 6)) [v10_1] ∧ PAIR_TYPE WORD (PAIR_TYPE BOOL WORD) x_6_x7_1_ v10_1) ∧
  (∀x_7_x8_1_ v.
     AG32_INSTRUCTION_TYPE (LoadMEM x_7_x8_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Loadmem» 58 7)) [v9_1] ∧ PAIR_TYPE WORD AG32_REG_IMMT_TYPE x_7_x8_1_ v9_1) ∧
  (∀x_8_x9_1_ v.
     AG32_INSTRUCTION_TYPE (LoadMEMByte x_8_x9_1_) v ⇔
     ∃v8_1. v = Conv (SOME (TypeStamp «Loadmembyte» 58 8)) [v8_1] ∧ PAIR_TYPE WORD AG32_REG_IMMT_TYPE x_8_x9_1_ v8_1) ∧
  (∀x_9_x10_1_ v.
     AG32_INSTRUCTION_TYPE (LoadUpperConstant x_9_x10_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Loadupperconstant» 58 9)) [v7_1] ∧ PAIR_TYPE WORD WORD x_9_x10_1_ v7_1) ∧
  (∀x_10_x11_1_ v.
     AG32_INSTRUCTION_TYPE (Normal x_10_x11_1_) v ⇔
     ∃v6_1.
       v = Conv (SOME (TypeStamp «Normal» 58 10)) [v6_1] ∧
       PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE WORD (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE)) x_10_x11_1_ v6_1) ∧
  (∀x_11_x12_1_ v.
     AG32_INSTRUCTION_TYPE (Out x_11_x12_1_) v ⇔
     ∃v5_1.
       v = Conv (SOME (TypeStamp «Out» 58 11)) [v5_1] ∧
       PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE WORD (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE)) x_11_x12_1_ v5_1) ∧
  (∀v. AG32_INSTRUCTION_TYPE ReservedInstr v ⇔ v = Conv (SOME (TypeStamp «Reservedinstr» 58 12)) []) ∧
  (∀x_12_x14_1_ v.
     AG32_INSTRUCTION_TYPE (Shift x_12_x14_1_) v ⇔
     ∃v3_1.
       v = Conv (SOME (TypeStamp «Shift» 58 13)) [v3_1] ∧
       PAIR_TYPE AG32_SHIFTT_TYPE (PAIR_TYPE WORD (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE)) x_12_x14_1_ v3_1) ∧
  (∀x_13_x15_1_ v.
     AG32_INSTRUCTION_TYPE (StoreMEM x_13_x15_1_) v ⇔
     ∃v2_1.
       v = Conv (SOME (TypeStamp «Storemem» 58 14)) [v2_1] ∧
       PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE x_13_x15_1_ v2_1) ∧
  ∀x_14_x16_1_ v.
    AG32_INSTRUCTION_TYPE (StoreMEMByte x_14_x16_1_) v ⇔
    ∃v1_1.
      v = Conv (SOME (TypeStamp «Storemembyte» 58 15)) [v1_1] ∧
      PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE x_14_x16_1_ v1_1 -/
def AG32_INSTRUCTION_TYPE : instruction → semanticPrimitives.v → Prop
  | instruction.Accelerator x_1_x1_1_, v =>
    ∃ v16_1,
      v = Conv (some (TypeStamp (implode (lit "Accelerator")) 58 0)) [v16_1] ∧
        PAIR_TYPE WORD AG32_REG_IMMT_TYPE x_1_x1_1_ v16_1
  | instruction.In x_2_x2_1_, v =>
    ∃ v15_1, v = Conv (some (TypeStamp (implode (lit "In")) 58 1)) [v15_1] ∧ WORD x_2_x2_1_ v15_1
  | instruction.Interrupt, v => v = Conv (some (TypeStamp (implode (lit "Interrupt_1")) 58 2)) []
  | instruction.Jump x_3_x4_1_, v =>
    ∃ v13_1,
      v = Conv (some (TypeStamp (implode (lit "Jump")) 58 3)) [v13_1] ∧
        PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE WORD AG32_REG_IMMT_TYPE) x_3_x4_1_ v13_1
  | instruction.JumpIfNotZero x_4_x5_1_, v =>
    ∃ v12_1,
      v = Conv (some (TypeStamp (implode (lit "Jumpifnotzero")) 58 4)) [v12_1] ∧
        PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE))
          x_4_x5_1_ v12_1
  | instruction.JumpIfZero x_5_x6_1_, v =>
    ∃ v11_1,
      v = Conv (some (TypeStamp (implode (lit "Jumpifzero")) 58 5)) [v11_1] ∧
        PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE))
          x_5_x6_1_ v11_1
  | instruction.LoadConstant x_6_x7_1_, v =>
    ∃ v10_1,
      v = Conv (some (TypeStamp (implode (lit "Loadconstant")) 58 6)) [v10_1] ∧
        PAIR_TYPE WORD (PAIR_TYPE BOOL WORD) x_6_x7_1_ v10_1
  | instruction.LoadMEM x_7_x8_1_, v =>
    ∃ v9_1,
      v = Conv (some (TypeStamp (implode (lit "Loadmem")) 58 7)) [v9_1] ∧ PAIR_TYPE WORD AG32_REG_IMMT_TYPE x_7_x8_1_ v9_1
  | instruction.LoadMEMByte x_8_x9_1_, v =>
    ∃ v8_1,
      v = Conv (some (TypeStamp (implode (lit "Loadmembyte")) 58 8)) [v8_1] ∧
        PAIR_TYPE WORD AG32_REG_IMMT_TYPE x_8_x9_1_ v8_1
  | instruction.LoadUpperConstant x_9_x10_1_, v =>
    ∃ v7_1,
      v = Conv (some (TypeStamp (implode (lit "Loadupperconstant")) 58 9)) [v7_1] ∧ PAIR_TYPE WORD WORD x_9_x10_1_ v7_1
  | instruction.Normal x_10_x11_1_, v =>
    ∃ v6_1,
      v = Conv (some (TypeStamp (implode (lit "Normal")) 58 10)) [v6_1] ∧
        PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE WORD (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE)) x_10_x11_1_ v6_1
  | instruction.Out x_11_x12_1_, v =>
    ∃ v5_1,
      v = Conv (some (TypeStamp (implode (lit "Out")) 58 11)) [v5_1] ∧
        PAIR_TYPE AG32_FUNCT_TYPE (PAIR_TYPE WORD (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE)) x_11_x12_1_ v5_1
  | instruction.ReservedInstr, v => v = Conv (some (TypeStamp (implode (lit "Reservedinstr")) 58 12)) []
  | instruction.Shift x_12_x14_1_, v =>
    ∃ v3_1,
      v = Conv (some (TypeStamp (implode (lit "Shift")) 58 13)) [v3_1] ∧
        PAIR_TYPE AG32_SHIFTT_TYPE (PAIR_TYPE WORD (PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE)) x_12_x14_1_ v3_1
  | instruction.StoreMEM x_13_x15_1_, v =>
    ∃ v2_1,
      v = Conv (some (TypeStamp (implode (lit "Storemem")) 58 14)) [v2_1] ∧
        PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE x_13_x15_1_ v2_1
  | instruction.StoreMEMByte x_14_x16_1_, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "Storemembyte")) 58 15)) [v1_1] ∧
        PAIR_TYPE AG32_REG_IMMT_TYPE AG32_REG_IMMT_TYPE x_14_x16_1_ v1_1

/- HOL4: ∀a b c. ag32_enc_Mem_Store a b c = ag32_enc (Inst (Mem Store a (Addr b c))) -/
def ag32_enc_Mem_Store (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Store a (Addr b c)))

/- HOL4: ∀a b c. ag32_enc_Mem_Store8 a b c = ag32_enc (Inst (Mem Store8 a (Addr b c))) -/
def ag32_enc_Mem_Store8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Store8 a (Addr b c)))

/- HOL4: ∀a b c. ag32_enc_Mem_Store32 a b c = ag32_enc (Inst (Mem Store32 a (Addr b c))) -/
def ag32_enc_Mem_Store32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Store32 a (Addr b c)))

/- HOL4: ∀a b c. ag32_enc_Mem_Store16 a b c = ag32_enc (Inst (Mem Store16 a (Addr b c))) -/
def ag32_enc_Mem_Store16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Store16 a (Addr b c)))

/- HOL4: ∀a b c. ag32_enc_Mem_Load a b c = ag32_enc (Inst (Mem Load a (Addr b c))) -/
def ag32_enc_Mem_Load (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Load a (Addr b c)))

/- HOL4: ∀a b c. ag32_enc_Mem_Load8 a b c = ag32_enc (Inst (Mem Load8 a (Addr b c))) -/
def ag32_enc_Mem_Load8 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Load8 a (Addr b c)))

/- HOL4: ∀a b c. ag32_enc_Mem_Load32 a b c = ag32_enc (Inst (Mem Load32 a (Addr b c))) -/
def ag32_enc_Mem_Load32 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Load32 a (Addr b c)))

/- HOL4: ∀a b c. ag32_enc_Mem_Load16 a b c = ag32_enc (Inst (Mem Load16 a (Addr b c))) -/
def ag32_enc_Mem_Load16 (a : Nat) (b : Nat) (c : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (Mem Load16 a (Addr b c)))

/- HOL4: ∀i a. ag32_enc_Loc i a = ag32_enc (Loc i a) -/
def ag32_enc_Loc (i : Nat) (a : Int) : List (word (Fin 8)) := ag32_enc (Loc i a)

/- HOL4: ∀cmp r i a. ag32_enc_JumpCmp_Reg cmp r i a = ag32_enc (JumpCmp cmp r (Reg i) a) -/
def ag32_enc_JumpCmp_Reg (cmp : asm.cmp) (r : Nat) (i : Nat) (a : Int) : List (word (Fin 8)) :=
  ag32_enc (JumpCmp cmp r (asm.Reg i) a)

/- HOL4: ∀cmp r i a. ag32_enc_JumpCmp_Imm cmp r i a = ag32_enc (JumpCmp cmp r (Imm i) a) -/
def ag32_enc_JumpCmp_Imm (cmp : asm.cmp) (r : Nat) (i : Int) (a : Int) : List (word (Fin 8)) :=
  ag32_enc (JumpCmp cmp r (asm.Imm i) a)

/- HOL4: ∀n c. ag32_enc_Const n c = ag32_enc (Inst (Const n c)) -/
def ag32_enc_Const (n : Nat) (c : Int) : List (word (Fin 8)) := ag32_enc (Inst (Const n c))

/- HOL4: ∀bop r1 r2 i. ag32_enc_Binop_Imm bop r1 r2 i = ag32_enc (Inst (Arith (Binop bop r1 r2 (Imm i)))) -/
def ag32_enc_Binop_Imm (bop : binop) (r1 : Nat) (r2 : Nat) (i : Int) : List (word (Fin 8)) :=
  ag32_enc (Inst (asm.Arith (Binop bop r1 r2 (asm.Imm i))))

end ag32Prog
