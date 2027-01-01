import CakeML.Basis.BasisProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Dafny.DafnyAst
import CakeML.CvTranslator.CvNested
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
import CakeML.Prelude.InitialAlgebra
import CakeML.Prelude.Int
import CakeML.Prelude.LazyAppend
import CakeML.Prelude.List
import CakeML.Prelude.Llist
import CakeML.Prelude.LlistExtra
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.M21Library
import CakeML.Prelude.M21LibraryB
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
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Gram
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_astProg
open HOL
open basisProg (basisProg_env_9)
open dafny_ast (bin_op exp lhs_exp member_decl program rhs_exp statement type un_op)
open ml_prog (write_cons)
open ml_translator (BOOL INT LIST_TYPE PAIR_TYPE STRING_TYPE)
open mlstring (implode mlstring)
open semanticPrimitives (Conv TypeStamp sem_env stamp v)

/- HOL4: dafny_astProg_env =
  write_cons «Arrt» (1,TypeStamp «Arrt» 41 3)
    (write_cons «Strt» (0,TypeStamp «Strt» 41 2)
       (write_cons «Intt» (0,TypeStamp «Intt» 41 1) (write_cons «Boolt» (0,TypeStamp «Boolt» 41 0) basisProg_env_9))) -/
def dafny_astProg_env : sem_env v :=
  write_cons (implode (lit "Arrt")) (1, TypeStamp (implode (lit "Arrt")) 41 3)
    (write_cons (implode (lit "Strt")) (0, TypeStamp (implode (lit "Strt")) 41 2)
      (write_cons (implode (lit "Intt")) (0, TypeStamp (implode (lit "Intt")) 41 1)
        (write_cons (implode (lit "Boolt")) (0, TypeStamp (implode (lit "Boolt")) 41 0) basisProg_env_9)))

/- HOL4: dafny_astProg_env_0 =
  write_cons «Strl» (1,TypeStamp «Strl» 42 2)
    (write_cons «Intl» (1,TypeStamp «Intl» 42 1) (write_cons «Booll» (1,TypeStamp «Booll» 42 0) dafny_astProg_env)) -/
def dafny_astProg_env_0 : sem_env v :=
  write_cons (implode (lit "Strl")) (1, TypeStamp (implode (lit "Strl")) 42 2)
    (write_cons (implode (lit "Intl")) (1, TypeStamp (implode (lit "Intl")) 42 1)
      (write_cons (implode (lit "Booll")) (1, TypeStamp (implode (lit "Booll")) 42 0) dafny_astProg_env))

/- HOL4: dafny_astProg_env_1 = write_cons «Not» (0,TypeStamp «Not» 43 0) dafny_astProg_env_0 -/
def dafny_astProg_env_1 : sem_env v :=
  write_cons (implode (lit "Not")) (0, TypeStamp (implode (lit "Not")) 43 0) dafny_astProg_env_0

/- HOL4: dafny_astProg_env_2 =
  write_cons «Mod» (0,TypeStamp «Mod» 44 12)
    (write_cons «Div_1» (0,TypeStamp «Div_1» 44 11)
       (write_cons «Imp» (0,TypeStamp «Imp» 44 10)
          (write_cons «Or» (0,TypeStamp «Or» 44 9)
             (write_cons «And» (0,TypeStamp «And» 44 8)
                (write_cons «Mul» (0,TypeStamp «Mul» 44 7)
                   (write_cons «Add» (0,TypeStamp «Add» 44 6)
                      (write_cons «Sub» (0,TypeStamp «Sub» 44 5)
                         (write_cons «Neq» (0,TypeStamp «Neq» 44 4)
                            (write_cons «Eq» (0,TypeStamp «Eq» 44 3)
                               (write_cons «Ge» (0,TypeStamp «Ge» 44 2)
                                  (write_cons «Le» (0,TypeStamp «Le» 44 1)
                                     (write_cons «Lt» (0,TypeStamp «Lt» 44 0) dafny_astProg_env_1)))))))))))) -/
def dafny_astProg_env_2 : sem_env v :=
  write_cons (implode (lit "Mod")) (0, TypeStamp (implode (lit "Mod")) 44 12)
    (write_cons (implode (lit "Div_1")) (0, TypeStamp (implode (lit "Div_1")) 44 11)
      (write_cons (implode (lit "Imp")) (0, TypeStamp (implode (lit "Imp")) 44 10)
        (write_cons (implode (lit "Or")) (0, TypeStamp (implode (lit "Or")) 44 9)
          (write_cons (implode (lit "And")) (0, TypeStamp (implode (lit "And")) 44 8)
            (write_cons (implode (lit "Mul")) (0, TypeStamp (implode (lit "Mul")) 44 7)
              (write_cons (implode (lit "Add")) (0, TypeStamp (implode (lit "Add")) 44 6)
                (write_cons (implode (lit "Sub")) (0, TypeStamp (implode (lit "Sub")) 44 5)
                  (write_cons (implode (lit "Neq")) (0, TypeStamp (implode (lit "Neq")) 44 4)
                    (write_cons (implode (lit "Eq")) (0, TypeStamp (implode (lit "Eq")) 44 3)
                      (write_cons (implode (lit "Ge")) (0, TypeStamp (implode (lit "Ge")) 44 2)
                        (write_cons (implode (lit "Le")) (0, TypeStamp (implode (lit "Le")) 44 1)
                          (write_cons (implode (lit "Lt")) (0, TypeStamp (implode (lit "Lt")) 44 0)
                            dafny_astProg_env_1))))))))))))

/- HOL4: dafny_astProg_env_3 =
  write_cons «Setprev» (1,TypeStamp «Setprev» 45 15)
    (write_cons «Prevheap» (1,TypeStamp «Prevheap» 45 14)
       (write_cons «Prev» (1,TypeStamp «Prev» 45 13)
          (write_cons «Forallheap» (2,TypeStamp «Forallheap» 45 12)
             (write_cons «Let» (2,TypeStamp «Let» 45 11)
                (write_cons «Oldheap» (1,TypeStamp «Oldheap» 45 10)
                   (write_cons «Old» (1,TypeStamp «Old» 45 9)
                      (write_cons «Forall» (2,TypeStamp «Forall» 45 8)
                         (write_cons «Funcall» (2,TypeStamp «Funcall» 45 7)
                            (write_cons «Arrsel» (2,TypeStamp «Arrsel» 45 6)
                               (write_cons «Arrlen» (1,TypeStamp «Arrlen» 45 5)
                                  (write_cons «Binop» (3,TypeStamp «Binop» 45 4)
                                     (write_cons «Unop» (2,TypeStamp «Unop» 45 3)
                                        (write_cons «Exp_if» (3,TypeStamp «Exp_if» 45 2)
                                           (write_cons «Var» (1,TypeStamp «Var» 45 1)
                                              (write_cons «Lit» (1,TypeStamp «Lit» 45 0) dafny_astProg_env_2))))))))))))))) -/
def dafny_astProg_env_3 : sem_env v :=
  write_cons (implode (lit "Setprev")) (1, TypeStamp (implode (lit "Setprev")) 45 15)
    (write_cons (implode (lit "Prevheap")) (1, TypeStamp (implode (lit "Prevheap")) 45 14)
      (write_cons (implode (lit "Prev")) (1, TypeStamp (implode (lit "Prev")) 45 13)
        (write_cons (implode (lit "Forallheap")) (2, TypeStamp (implode (lit "Forallheap")) 45 12)
          (write_cons (implode (lit "Let")) (2, TypeStamp (implode (lit "Let")) 45 11)
            (write_cons (implode (lit "Oldheap")) (1, TypeStamp (implode (lit "Oldheap")) 45 10)
              (write_cons (implode (lit "Old")) (1, TypeStamp (implode (lit "Old")) 45 9)
                (write_cons (implode (lit "Forall")) (2, TypeStamp (implode (lit "Forall")) 45 8)
                  (write_cons (implode (lit "Funcall")) (2, TypeStamp (implode (lit "Funcall")) 45 7)
                    (write_cons (implode (lit "Arrsel")) (2, TypeStamp (implode (lit "Arrsel")) 45 6)
                      (write_cons (implode (lit "Arrlen")) (1, TypeStamp (implode (lit "Arrlen")) 45 5)
                        (write_cons (implode (lit "Binop")) (3, TypeStamp (implode (lit "Binop")) 45 4)
                          (write_cons (implode (lit "Unop")) (2, TypeStamp (implode (lit "Unop")) 45 3)
                            (write_cons (implode (lit "Exp_if")) (3, TypeStamp (implode (lit "Exp_if")) 45 2)
                              (write_cons (implode (lit "Var")) (1, TypeStamp (implode (lit "Var")) 45 1)
                                (write_cons (implode (lit "Lit")) (1, TypeStamp (implode (lit "Lit")) 45 0)
                                  dafny_astProg_env_2)))))))))))))))

/- HOL4: dafny_astProg_env_4 =
  write_cons «Arralloc» (3,TypeStamp «Arralloc» 46 1)
    (write_cons «Exprhs» (1,TypeStamp «Exprhs» 46 0) dafny_astProg_env_3) -/
def dafny_astProg_env_4 : sem_env v :=
  write_cons (implode (lit "Arralloc")) (3, TypeStamp (implode (lit "Arralloc")) 46 1)
    (write_cons (implode (lit "Exprhs")) (1, TypeStamp (implode (lit "Exprhs")) 46 0) dafny_astProg_env_3)

/- HOL4: dafny_astProg_env_5 =
  write_cons «Arrsellhs» (2,TypeStamp «Arrsellhs» 47 1)
    (write_cons «Varlhs» (1,TypeStamp «Varlhs» 47 0) dafny_astProg_env_4) -/
def dafny_astProg_env_5 : sem_env v :=
  write_cons (implode (lit "Arrsellhs")) (2, TypeStamp (implode (lit "Arrsellhs")) 47 1)
    (write_cons (implode (lit "Varlhs")) (1, TypeStamp (implode (lit "Varlhs")) 47 0) dafny_astProg_env_4)

/- HOL4: dafny_astProg_env_6 =
  write_cons «Return» (0,TypeStamp «Return» 48 9)
    (write_cons «Metcall» (3,TypeStamp «Metcall» 48 8)
       (write_cons «Print» (2,TypeStamp «Print» 48 7)
          (write_cons «While» (5,TypeStamp «While» 48 6)
             (write_cons «Assign» (1,TypeStamp «Assign» 48 5)
                (write_cons «Dec» (2,TypeStamp «Dec» 48 4)
                   (write_cons «If» (3,TypeStamp «If» 48 3)
                      (write_cons «Then» (2,TypeStamp «Then» 48 2)
                         (write_cons «Assert» (1,TypeStamp «Assert» 48 1)
                            (write_cons «Skip» (0,TypeStamp «Skip» 48 0) dafny_astProg_env_5))))))))) -/
def dafny_astProg_env_6 : sem_env v :=
  write_cons (implode (lit "Return")) (0, TypeStamp (implode (lit "Return")) 48 9)
    (write_cons (implode (lit "Metcall")) (3, TypeStamp (implode (lit "Metcall")) 48 8)
      (write_cons (implode (lit "Print")) (2, TypeStamp (implode (lit "Print")) 48 7)
        (write_cons (implode (lit "While")) (5, TypeStamp (implode (lit "While")) 48 6)
          (write_cons (implode (lit "Assign")) (1, TypeStamp (implode (lit "Assign")) 48 5)
            (write_cons (implode (lit "Dec")) (2, TypeStamp (implode (lit "Dec")) 48 4)
              (write_cons (implode (lit "If")) (3, TypeStamp (implode (lit "If")) 48 3)
                (write_cons (implode (lit "Then")) (2, TypeStamp (implode (lit "Then")) 48 2)
                  (write_cons (implode (lit "Assert")) (1, TypeStamp (implode (lit "Assert")) 48 1)
                    (write_cons (implode (lit "Skip")) (0, TypeStamp (implode (lit "Skip")) 48 0)
                      dafny_astProg_env_5)))))))))

/- HOL4: dafny_astProg_env_7 =
  write_cons «Function» (7,TypeStamp «Function» 49 1)
    (write_cons «Method» (9,TypeStamp «Method» 49 0) dafny_astProg_env_6) -/
def dafny_astProg_env_7 : sem_env v :=
  write_cons (implode (lit "Function")) (7, TypeStamp (implode (lit "Function")) 49 1)
    (write_cons (implode (lit "Method")) (9, TypeStamp (implode (lit "Method")) 49 0) dafny_astProg_env_6)

/- HOL4: dafny_astProg_env_8 = write_cons «Program» (1,TypeStamp «Program» 50 0) dafny_astProg_env_7 -/
def dafny_astProg_env_8 : sem_env v :=
  write_cons (implode (lit "Program")) (1, TypeStamp (implode (lit "Program")) 50 0) dafny_astProg_env_7

/- HOL4: ∀v. DAFNY_AST_UN_OP_TYPE Not v ⇔ v = Conv (SOME (TypeStamp «Not» 43 0)) [] -/
def DAFNY_AST_UN_OP_TYPE : un_op → semanticPrimitives.v → Prop
  | un_op.Not, v => v = Conv (some (TypeStamp (implode (lit "Not")) 43 0)) []

/- HOL4: (∀v. DAFNY_AST_TYPE_TYPE BoolT v ⇔ v = Conv (SOME (TypeStamp «Boolt» 41 0)) []) ∧
  (∀v. DAFNY_AST_TYPE_TYPE IntT v ⇔ v = Conv (SOME (TypeStamp «Intt» 41 1)) []) ∧
  (∀v. DAFNY_AST_TYPE_TYPE StrT v ⇔ v = Conv (SOME (TypeStamp «Strt» 41 2)) []) ∧
  ∀x_1_x4_1_ v.
    DAFNY_AST_TYPE_TYPE (ArrT x_1_x4_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Arrt» 41 3)) [v1_1] ∧ DAFNY_AST_TYPE_TYPE x_1_x4_1_ v1_1 -/
def DAFNY_AST_TYPE_TYPE : type → semanticPrimitives.v → Prop
  | type.BoolT, v => v = Conv (some (TypeStamp (implode (lit "Boolt")) 41 0)) []
  | type.IntT, v => v = Conv (some (TypeStamp (implode (lit "Intt")) 41 1)) []
  | type.StrT, v => v = Conv (some (TypeStamp (implode (lit "Strt")) 41 2)) []
  | type.ArrT x_1_x4_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Arrt")) 41 3)) [v1_1] ∧ DAFNY_AST_TYPE_TYPE x_1_x4_1_ v1_1

/- HOL4: (∀v. DAFNY_AST_BIN_OP_TYPE Lt v ⇔ v = Conv (SOME (TypeStamp «Lt» 44 0)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Le v ⇔ v = Conv (SOME (TypeStamp «Le» 44 1)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Ge v ⇔ v = Conv (SOME (TypeStamp «Ge» 44 2)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Eq v ⇔ v = Conv (SOME (TypeStamp «Eq» 44 3)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Neq v ⇔ v = Conv (SOME (TypeStamp «Neq» 44 4)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Sub v ⇔ v = Conv (SOME (TypeStamp «Sub» 44 5)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Add v ⇔ v = Conv (SOME (TypeStamp «Add» 44 6)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Mul v ⇔ v = Conv (SOME (TypeStamp «Mul» 44 7)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE And v ⇔ v = Conv (SOME (TypeStamp «And» 44 8)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Or v ⇔ v = Conv (SOME (TypeStamp «Or» 44 9)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Imp v ⇔ v = Conv (SOME (TypeStamp «Imp» 44 10)) []) ∧
  (∀v. DAFNY_AST_BIN_OP_TYPE Div v ⇔ v = Conv (SOME (TypeStamp «Div_1» 44 11)) []) ∧
  ∀v. DAFNY_AST_BIN_OP_TYPE Mod v ⇔ v = Conv (SOME (TypeStamp «Mod» 44 12)) [] -/
def DAFNY_AST_BIN_OP_TYPE : bin_op → semanticPrimitives.v → Prop
  | bin_op.Lt, v => v = Conv (some (TypeStamp (implode (lit "Lt")) 44 0)) []
  | bin_op.Le, v => v = Conv (some (TypeStamp (implode (lit "Le")) 44 1)) []
  | bin_op.Ge, v => v = Conv (some (TypeStamp (implode (lit "Ge")) 44 2)) []
  | bin_op.Eq, v => v = Conv (some (TypeStamp (implode (lit "Eq")) 44 3)) []
  | bin_op.Neq, v => v = Conv (some (TypeStamp (implode (lit "Neq")) 44 4)) []
  | bin_op.Sub, v => v = Conv (some (TypeStamp (implode (lit "Sub")) 44 5)) []
  | bin_op.Add, v => v = Conv (some (TypeStamp (implode (lit "Add")) 44 6)) []
  | bin_op.Mul, v => v = Conv (some (TypeStamp (implode (lit "Mul")) 44 7)) []
  | bin_op.And, v => v = Conv (some (TypeStamp (implode (lit "And")) 44 8)) []
  | bin_op.Or, v => v = Conv (some (TypeStamp (implode (lit "Or")) 44 9)) []
  | bin_op.Imp, v => v = Conv (some (TypeStamp (implode (lit "Imp")) 44 10)) []
  | bin_op.Div, v => v = Conv (some (TypeStamp (implode (lit "Div_1")) 44 11)) []
  | bin_op.Mod, v => v = Conv (some (TypeStamp (implode (lit "Mod")) 44 12)) []

/- HOL4: (∀x_1_x1_1_ v.
     DAFNY_AST_LIT_TYPE (BoolL x_1_x1_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Booll» 42 0)) [v3_1] ∧ BOOL x_1_x1_1_ v3_1) ∧
  (∀x_2_x2_1_ v.
     DAFNY_AST_LIT_TYPE (IntL x_2_x2_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Intl» 42 1)) [v2_1] ∧ INT x_2_x2_1_ v2_1) ∧
  ∀x_3_x3_1_ v.
    DAFNY_AST_LIT_TYPE (StrL x_3_x3_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Strl» 42 2)) [v1_1] ∧ STRING_TYPE x_3_x3_1_ v1_1 -/
def DAFNY_AST_LIT_TYPE : dafny_ast.lit → semanticPrimitives.v → Prop
  | dafny_ast.lit.BoolL x_1_x1_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Booll")) 42 0)) [v3_1] ∧ BOOL x_1_x1_1_ v3_1
  | dafny_ast.lit.IntL x_2_x2_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Intl")) 42 1)) [v2_1] ∧ INT x_2_x2_1_ v2_1
  | dafny_ast.lit.StrL x_3_x3_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Strl")) 42 2)) [v1_1] ∧ STRING_TYPE x_3_x3_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     DAFNY_AST_EXP_TYPE (Lit x_1_x1_1_) v ⇔
     ∃v16_1. v = Conv (SOME (TypeStamp «Lit» 45 0)) [v16_1] ∧ DAFNY_AST_LIT_TYPE x_1_x1_1_ v16_1) ∧
  (∀x_2_x2_1_ v.
     DAFNY_AST_EXP_TYPE (Var x_2_x2_1_) v ⇔
     ∃v15_1. v = Conv (SOME (TypeStamp «Var» 45 1)) [v15_1] ∧ STRING_TYPE x_2_x2_1_ v15_1) ∧
  (∀x_5_x3_1_ x_4_x3_2_ x_3_x3_3_ v.
     DAFNY_AST_EXP_TYPE (If x_5_x3_1_ x_4_x3_2_ x_3_x3_3_) v ⇔
     ∃v14_1 v14_2 v14_3.
       v = Conv (SOME (TypeStamp «Exp_if» 45 2)) [v14_1; v14_2; v14_3] ∧ DAFNY_AST_EXP_TYPE x_5_x3_1_ v14_1 ∧
       DAFNY_AST_EXP_TYPE x_4_x3_2_ v14_2 ∧ DAFNY_AST_EXP_TYPE x_3_x3_3_ v14_3) ∧
  (∀x_7_x4_1_ x_6_x4_2_ v.
     DAFNY_AST_EXP_TYPE (UnOp x_7_x4_1_ x_6_x4_2_) v ⇔
     ∃v13_1 v13_2.
       v = Conv (SOME (TypeStamp «Unop» 45 3)) [v13_1; v13_2] ∧ DAFNY_AST_UN_OP_TYPE x_7_x4_1_ v13_1 ∧
       DAFNY_AST_EXP_TYPE x_6_x4_2_ v13_2) ∧
  (∀x_9_x5_2_ x_8_x5_3_ x_10_x5_1_ v.
     DAFNY_AST_EXP_TYPE (BinOp x_10_x5_1_ x_9_x5_2_ x_8_x5_3_) v ⇔
     ∃v12_1 v12_2 v12_3.
       v = Conv (SOME (TypeStamp «Binop» 45 4)) [v12_1; v12_2; v12_3] ∧ DAFNY_AST_BIN_OP_TYPE x_10_x5_1_ v12_1 ∧
       DAFNY_AST_EXP_TYPE x_9_x5_2_ v12_2 ∧ DAFNY_AST_EXP_TYPE x_8_x5_3_ v12_3) ∧
  (∀x_11_x6_1_ v.
     DAFNY_AST_EXP_TYPE (ArrLen x_11_x6_1_) v ⇔
     ∃v11_1. v = Conv (SOME (TypeStamp «Arrlen» 45 5)) [v11_1] ∧ DAFNY_AST_EXP_TYPE x_11_x6_1_ v11_1) ∧
  (∀x_13_x7_1_ x_12_x7_2_ v.
     DAFNY_AST_EXP_TYPE (ArrSel x_13_x7_1_ x_12_x7_2_) v ⇔
     ∃v10_1 v10_2.
       v = Conv (SOME (TypeStamp «Arrsel» 45 6)) [v10_1; v10_2] ∧ DAFNY_AST_EXP_TYPE x_13_x7_1_ v10_1 ∧
       DAFNY_AST_EXP_TYPE x_12_x7_2_ v10_2) ∧
  (∀x_15_x8_1_ x_14_x8_2_ v.
     DAFNY_AST_EXP_TYPE (FunCall x_15_x8_1_ x_14_x8_2_) v ⇔
     ∃v9_1 v9_2.
       v = Conv (SOME (TypeStamp «Funcall» 45 7)) [v9_1; v9_2] ∧ STRING_TYPE x_15_x8_1_ v9_1 ∧
       LIST_TYPE DAFNY_AST_EXP_TYPE x_14_x8_2_ v9_2) ∧
  (∀x_17_x9_1_ x_16_x9_2_ v.
     DAFNY_AST_EXP_TYPE (Forall x_17_x9_1_ x_16_x9_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Forall» 45 8)) [v8_1; v8_2] ∧
       PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE x_17_x9_1_ v8_1 ∧ DAFNY_AST_EXP_TYPE x_16_x9_2_ v8_2) ∧
  (∀x_18_x10_1_ v.
     DAFNY_AST_EXP_TYPE (Old x_18_x10_1_) v ⇔
     ∃v7_1. v = Conv (SOME (TypeStamp «Old» 45 9)) [v7_1] ∧ DAFNY_AST_EXP_TYPE x_18_x10_1_ v7_1) ∧
  (∀x_19_x11_1_ v.
     DAFNY_AST_EXP_TYPE (OldHeap x_19_x11_1_) v ⇔
     ∃v6_1. v = Conv (SOME (TypeStamp «Oldheap» 45 10)) [v6_1] ∧ DAFNY_AST_EXP_TYPE x_19_x11_1_ v6_1) ∧
  (∀x_21_x12_1_ x_20_x12_2_ v.
     DAFNY_AST_EXP_TYPE (Let x_21_x12_1_ x_20_x12_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Let» 45 11)) [v5_1; v5_2] ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_EXP_TYPE) x_21_x12_1_ v5_1 ∧ DAFNY_AST_EXP_TYPE x_20_x12_2_ v5_2) ∧
  (∀x_23_x13_1_ x_22_x13_2_ v.
     DAFNY_AST_EXP_TYPE (ForallHeap x_23_x13_1_ x_22_x13_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Forallheap» 45 12)) [v4_1; v4_2] ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_23_x13_1_ v4_1 ∧
       DAFNY_AST_EXP_TYPE x_22_x13_2_ v4_2) ∧
  (∀x_24_x14_1_ v.
     DAFNY_AST_EXP_TYPE (Prev x_24_x14_1_) v ⇔
     ∃v3_1. v = Conv (SOME (TypeStamp «Prev» 45 13)) [v3_1] ∧ DAFNY_AST_EXP_TYPE x_24_x14_1_ v3_1) ∧
  (∀x_25_x15_1_ v.
     DAFNY_AST_EXP_TYPE (PrevHeap x_25_x15_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Prevheap» 45 14)) [v2_1] ∧ DAFNY_AST_EXP_TYPE x_25_x15_1_ v2_1) ∧
  ∀x_26_x16_1_ v.
    DAFNY_AST_EXP_TYPE (SetPrev x_26_x16_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Setprev» 45 15)) [v1_1] ∧ DAFNY_AST_EXP_TYPE x_26_x16_1_ v1_1 -/
def DAFNY_AST_EXP_TYPE : exp → semanticPrimitives.v → Prop
  | exp.Lit x_1_x1_1_, v =>
    ∃ v16_1, v = Conv (some (TypeStamp (implode (lit "Lit")) 45 0)) [v16_1] ∧ DAFNY_AST_LIT_TYPE x_1_x1_1_ v16_1
  | exp.Var x_2_x2_1_, v =>
    ∃ v15_1, v = Conv (some (TypeStamp (implode (lit "Var")) 45 1)) [v15_1] ∧ STRING_TYPE x_2_x2_1_ v15_1
  | exp.Exp_If x_5_x3_1_ x_4_x3_2_ x_3_x3_3_, v =>
    ∃ v14_1 v14_2 v14_3,
      v = Conv (some (TypeStamp (implode (lit "Exp_if")) 45 2)) [v14_1, v14_2, v14_3] ∧
        DAFNY_AST_EXP_TYPE x_5_x3_1_ v14_1 ∧ DAFNY_AST_EXP_TYPE x_4_x3_2_ v14_2 ∧ DAFNY_AST_EXP_TYPE x_3_x3_3_ v14_3
  | exp.UnOp x_7_x4_1_ x_6_x4_2_, v =>
    ∃ v13_1 v13_2,
      v = Conv (some (TypeStamp (implode (lit "Unop")) 45 3)) [v13_1, v13_2] ∧
        DAFNY_AST_UN_OP_TYPE x_7_x4_1_ v13_1 ∧ DAFNY_AST_EXP_TYPE x_6_x4_2_ v13_2
  | exp.BinOp x_10_x5_1_ x_9_x5_2_ x_8_x5_3_, v =>
    ∃ v12_1 v12_2 v12_3,
      v = Conv (some (TypeStamp (implode (lit "Binop")) 45 4)) [v12_1, v12_2, v12_3] ∧
        DAFNY_AST_BIN_OP_TYPE x_10_x5_1_ v12_1 ∧ DAFNY_AST_EXP_TYPE x_9_x5_2_ v12_2 ∧ DAFNY_AST_EXP_TYPE x_8_x5_3_ v12_3
  | exp.ArrLen x_11_x6_1_, v =>
    ∃ v11_1, v = Conv (some (TypeStamp (implode (lit "Arrlen")) 45 5)) [v11_1] ∧ DAFNY_AST_EXP_TYPE x_11_x6_1_ v11_1
  | exp.ArrSel x_13_x7_1_ x_12_x7_2_, v =>
    ∃ v10_1 v10_2,
      v = Conv (some (TypeStamp (implode (lit "Arrsel")) 45 6)) [v10_1, v10_2] ∧
        DAFNY_AST_EXP_TYPE x_13_x7_1_ v10_1 ∧ DAFNY_AST_EXP_TYPE x_12_x7_2_ v10_2
  | exp.FunCall x_15_x8_1_ x_14_x8_2_, v =>
    ∃ v9_1 v9_2,
      v = Conv (some (TypeStamp (implode (lit "Funcall")) 45 7)) [v9_1, v9_2] ∧
        STRING_TYPE x_15_x8_1_ v9_1 ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_14_x8_2_ v9_2
  | exp.Forall x_17_x9_1_ x_16_x9_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Forall")) 45 8)) [v8_1, v8_2] ∧
        PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE x_17_x9_1_ v8_1 ∧ DAFNY_AST_EXP_TYPE x_16_x9_2_ v8_2
  | exp.Old x_18_x10_1_, v =>
    ∃ v7_1, v = Conv (some (TypeStamp (implode (lit "Old")) 45 9)) [v7_1] ∧ DAFNY_AST_EXP_TYPE x_18_x10_1_ v7_1
  | exp.OldHeap x_19_x11_1_, v =>
    ∃ v6_1, v = Conv (some (TypeStamp (implode (lit "Oldheap")) 45 10)) [v6_1] ∧ DAFNY_AST_EXP_TYPE x_19_x11_1_ v6_1
  | exp.Let x_21_x12_1_ x_20_x12_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Let")) 45 11)) [v5_1, v5_2] ∧
        LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_EXP_TYPE) x_21_x12_1_ v5_1 ∧ DAFNY_AST_EXP_TYPE x_20_x12_2_ v5_2
  | exp.ForallHeap x_23_x13_1_ x_22_x13_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Forallheap")) 45 12)) [v4_1, v4_2] ∧
        LIST_TYPE DAFNY_AST_EXP_TYPE x_23_x13_1_ v4_1 ∧ DAFNY_AST_EXP_TYPE x_22_x13_2_ v4_2
  | exp.Prev x_24_x14_1_, v =>
    ∃ v3_1, v = Conv (some (TypeStamp (implode (lit "Prev")) 45 13)) [v3_1] ∧ DAFNY_AST_EXP_TYPE x_24_x14_1_ v3_1
  | exp.PrevHeap x_25_x15_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Prevheap")) 45 14)) [v2_1] ∧ DAFNY_AST_EXP_TYPE x_25_x15_1_ v2_1
  | exp.SetPrev x_26_x16_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Setprev")) 45 15)) [v1_1] ∧ DAFNY_AST_EXP_TYPE x_26_x16_1_ v1_1

/- HOL4: (∀x_1_x1_1_ v.
     DAFNY_AST_LHS_EXP_TYPE (VarLhs x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Varlhs» 47 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ v.
    DAFNY_AST_LHS_EXP_TYPE (ArrSelLhs x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Arrsellhs» 47 1)) [v1_1; v1_2] ∧ DAFNY_AST_EXP_TYPE x_3_x2_1_ v1_1 ∧
      DAFNY_AST_EXP_TYPE x_2_x2_2_ v1_2 -/
def DAFNY_AST_LHS_EXP_TYPE : lhs_exp → semanticPrimitives.v → Prop
  | lhs_exp.VarLhs x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Varlhs")) 47 0)) [v2_1] ∧ STRING_TYPE x_1_x1_1_ v2_1
  | lhs_exp.ArrSelLhs x_3_x2_1_ x_2_x2_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Arrsellhs")) 47 1)) [v1_1, v1_2] ∧
        DAFNY_AST_EXP_TYPE x_3_x2_1_ v1_1 ∧ DAFNY_AST_EXP_TYPE x_2_x2_2_ v1_2

/- HOL4: (∀x_1_x1_1_ v.
     DAFNY_AST_RHS_EXP_TYPE (ExpRhs x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Exprhs» 46 0)) [v2_1] ∧ DAFNY_AST_EXP_TYPE x_1_x1_1_ v2_1) ∧
  ∀x_4_x2_1_ x_3_x2_2_ x_2_x2_3_ v.
    DAFNY_AST_RHS_EXP_TYPE (ArrAlloc x_4_x2_1_ x_3_x2_2_ x_2_x2_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Arralloc» 46 1)) [v1_1; v1_2; v1_3] ∧ DAFNY_AST_EXP_TYPE x_4_x2_1_ v1_1 ∧
      DAFNY_AST_EXP_TYPE x_3_x2_2_ v1_2 ∧ DAFNY_AST_TYPE_TYPE x_2_x2_3_ v1_3 -/
def DAFNY_AST_RHS_EXP_TYPE : rhs_exp → semanticPrimitives.v → Prop
  | rhs_exp.ExpRhs x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Exprhs")) 46 0)) [v2_1] ∧ DAFNY_AST_EXP_TYPE x_1_x1_1_ v2_1
  | rhs_exp.ArrAlloc x_4_x2_1_ x_3_x2_2_ x_2_x2_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Arralloc")) 46 1)) [v1_1, v1_2, v1_3] ∧
        DAFNY_AST_EXP_TYPE x_4_x2_1_ v1_1 ∧ DAFNY_AST_EXP_TYPE x_3_x2_2_ v1_2 ∧ DAFNY_AST_TYPE_TYPE x_2_x2_3_ v1_3

/- HOL4: (∀v. DAFNY_AST_STATEMENT_TYPE Skip v ⇔ v = Conv (SOME (TypeStamp «Skip» 48 0)) []) ∧
  (∀x_1_x2_1_ v.
     DAFNY_AST_STATEMENT_TYPE (Assert x_1_x2_1_) v ⇔
     ∃v9_1. v = Conv (SOME (TypeStamp «Assert» 48 1)) [v9_1] ∧ DAFNY_AST_EXP_TYPE x_1_x2_1_ v9_1) ∧
  (∀x_3_x3_1_ x_2_x3_2_ v.
     DAFNY_AST_STATEMENT_TYPE (Then x_3_x3_1_ x_2_x3_2_) v ⇔
     ∃v8_1 v8_2.
       v = Conv (SOME (TypeStamp «Then» 48 2)) [v8_1; v8_2] ∧ DAFNY_AST_STATEMENT_TYPE x_3_x3_1_ v8_1 ∧
       DAFNY_AST_STATEMENT_TYPE x_2_x3_2_ v8_2) ∧
  (∀x_6_x4_1_ x_5_x4_2_ x_4_x4_3_ v.
     DAFNY_AST_STATEMENT_TYPE (If x_6_x4_1_ x_5_x4_2_ x_4_x4_3_) v ⇔
     ∃v7_1 v7_2 v7_3.
       v = Conv (SOME (TypeStamp «If» 48 3)) [v7_1; v7_2; v7_3] ∧ DAFNY_AST_EXP_TYPE x_6_x4_1_ v7_1 ∧
       DAFNY_AST_STATEMENT_TYPE x_5_x4_2_ v7_2 ∧ DAFNY_AST_STATEMENT_TYPE x_4_x4_3_ v7_3) ∧
  (∀x_8_x5_1_ x_7_x5_2_ v.
     DAFNY_AST_STATEMENT_TYPE (Dec x_8_x5_1_ x_7_x5_2_) v ⇔
     ∃v6_1 v6_2.
       v = Conv (SOME (TypeStamp «Dec» 48 4)) [v6_1; v6_2] ∧ PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE x_8_x5_1_ v6_1 ∧
       DAFNY_AST_STATEMENT_TYPE x_7_x5_2_ v6_2) ∧
  (∀x_9_x6_1_ v.
     DAFNY_AST_STATEMENT_TYPE (Assign x_9_x6_1_) v ⇔
     ∃v5_1.
       v = Conv (SOME (TypeStamp «Assign» 48 5)) [v5_1] ∧
       LIST_TYPE (PAIR_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_RHS_EXP_TYPE) x_9_x6_1_ v5_1) ∧
  (∀x_14_x7_1_ x_13_x7_2_ x_12_x7_3_ x_11_x7_4_ x_10_x7_5_ v.
     DAFNY_AST_STATEMENT_TYPE (While x_14_x7_1_ x_13_x7_2_ x_12_x7_3_ x_11_x7_4_ x_10_x7_5_) v ⇔
     ∃v4_1 v4_2 v4_3 v4_4 v4_5.
       v = Conv (SOME (TypeStamp «While» 48 6)) [v4_1; v4_2; v4_3; v4_4; v4_5] ∧ DAFNY_AST_EXP_TYPE x_14_x7_1_ v4_1 ∧
       LIST_TYPE DAFNY_AST_EXP_TYPE x_13_x7_2_ v4_2 ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_12_x7_3_ v4_3 ∧
       LIST_TYPE DAFNY_AST_EXP_TYPE x_11_x7_4_ v4_4 ∧ DAFNY_AST_STATEMENT_TYPE x_10_x7_5_ v4_5) ∧
  (∀x_16_x8_1_ x_15_x8_2_ v.
     DAFNY_AST_STATEMENT_TYPE (Print x_16_x8_1_ x_15_x8_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Print» 48 7)) [v3_1; v3_2] ∧ DAFNY_AST_EXP_TYPE x_16_x8_1_ v3_1 ∧
       DAFNY_AST_TYPE_TYPE x_15_x8_2_ v3_2) ∧
  (∀x_19_x9_1_ x_18_x9_2_ x_17_x9_3_ v.
     DAFNY_AST_STATEMENT_TYPE (MetCall x_19_x9_1_ x_18_x9_2_ x_17_x9_3_) v ⇔
     ∃v2_1 v2_2 v2_3.
       v = Conv (SOME (TypeStamp «Metcall» 48 8)) [v2_1; v2_2; v2_3] ∧
       LIST_TYPE DAFNY_AST_LHS_EXP_TYPE x_19_x9_1_ v2_1 ∧ STRING_TYPE x_18_x9_2_ v2_2 ∧
       LIST_TYPE DAFNY_AST_EXP_TYPE x_17_x9_3_ v2_3) ∧
  ∀v. DAFNY_AST_STATEMENT_TYPE Return v ⇔ v = Conv (SOME (TypeStamp «Return» 48 9)) [] -/
def DAFNY_AST_STATEMENT_TYPE : statement → semanticPrimitives.v → Prop
  | statement.Skip, v => v = Conv (some (TypeStamp (implode (lit "Skip")) 48 0)) []
  | statement.Assert x_1_x2_1_, v =>
    ∃ v9_1, v = Conv (some (TypeStamp (implode (lit "Assert")) 48 1)) [v9_1] ∧ DAFNY_AST_EXP_TYPE x_1_x2_1_ v9_1
  | statement.Then x_3_x3_1_ x_2_x3_2_, v =>
    ∃ v8_1 v8_2,
      v = Conv (some (TypeStamp (implode (lit "Then")) 48 2)) [v8_1, v8_2] ∧
        DAFNY_AST_STATEMENT_TYPE x_3_x3_1_ v8_1 ∧ DAFNY_AST_STATEMENT_TYPE x_2_x3_2_ v8_2
  | statement.If x_6_x4_1_ x_5_x4_2_ x_4_x4_3_, v =>
    ∃ v7_1 v7_2 v7_3,
      v = Conv (some (TypeStamp (implode (lit "If")) 48 3)) [v7_1, v7_2, v7_3] ∧
        DAFNY_AST_EXP_TYPE x_6_x4_1_ v7_1 ∧
          DAFNY_AST_STATEMENT_TYPE x_5_x4_2_ v7_2 ∧ DAFNY_AST_STATEMENT_TYPE x_4_x4_3_ v7_3
  | statement.Dec x_8_x5_1_ x_7_x5_2_, v =>
    ∃ v6_1 v6_2,
      v = Conv (some (TypeStamp (implode (lit "Dec")) 48 4)) [v6_1, v6_2] ∧
        PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE x_8_x5_1_ v6_1 ∧ DAFNY_AST_STATEMENT_TYPE x_7_x5_2_ v6_2
  | statement.Assign x_9_x6_1_, v =>
    ∃ v5_1,
      v = Conv (some (TypeStamp (implode (lit "Assign")) 48 5)) [v5_1] ∧
        LIST_TYPE (PAIR_TYPE DAFNY_AST_LHS_EXP_TYPE DAFNY_AST_RHS_EXP_TYPE) x_9_x6_1_ v5_1
  | statement.While x_14_x7_1_ x_13_x7_2_ x_12_x7_3_ x_11_x7_4_ x_10_x7_5_, v =>
    ∃ v4_1 v4_2 v4_3 v4_4 v4_5,
      v = Conv (some (TypeStamp (implode (lit "While")) 48 6)) [v4_1, v4_2, v4_3, v4_4, v4_5] ∧
        DAFNY_AST_EXP_TYPE x_14_x7_1_ v4_1 ∧
          LIST_TYPE DAFNY_AST_EXP_TYPE x_13_x7_2_ v4_2 ∧
            LIST_TYPE DAFNY_AST_EXP_TYPE x_12_x7_3_ v4_3 ∧
              LIST_TYPE DAFNY_AST_EXP_TYPE x_11_x7_4_ v4_4 ∧ DAFNY_AST_STATEMENT_TYPE x_10_x7_5_ v4_5
  | statement.Print x_16_x8_1_ x_15_x8_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Print")) 48 7)) [v3_1, v3_2] ∧
        DAFNY_AST_EXP_TYPE x_16_x8_1_ v3_1 ∧ DAFNY_AST_TYPE_TYPE x_15_x8_2_ v3_2
  | statement.MetCall x_19_x9_1_ x_18_x9_2_ x_17_x9_3_, v =>
    ∃ v2_1 v2_2 v2_3,
      v = Conv (some (TypeStamp (implode (lit "Metcall")) 48 8)) [v2_1, v2_2, v2_3] ∧
        LIST_TYPE DAFNY_AST_LHS_EXP_TYPE x_19_x9_1_ v2_1 ∧
          STRING_TYPE x_18_x9_2_ v2_2 ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_17_x9_3_ v2_3
  | statement.Return, v => v = Conv (some (TypeStamp (implode (lit "Return")) 48 9)) []

/- HOL4: (∀x_9_x1_1_ x_8_x1_2_ x_7_x1_3_ x_6_x1_4_ x_5_x1_5_ x_4_x1_6_ x_3_x1_7_ x_2_x1_8_ x_1_x1_9_ v.
     DAFNY_AST_MEMBER_DECL_TYPE
       (Method x_9_x1_1_ x_8_x1_2_ x_7_x1_3_ x_6_x1_4_ x_5_x1_5_ x_4_x1_6_ x_3_x1_7_ x_2_x1_8_ x_1_x1_9_) v ⇔
     ∃v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7 v2_8 v2_9.
       v = Conv (SOME (TypeStamp «Method» 49 0)) [v2_1; v2_2; v2_3; v2_4; v2_5; v2_6; v2_7; v2_8; v2_9] ∧
       STRING_TYPE x_9_x1_1_ v2_1 ∧ LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) x_8_x1_2_ v2_2 ∧
       LIST_TYPE DAFNY_AST_EXP_TYPE x_7_x1_3_ v2_3 ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_6_x1_4_ v2_4 ∧
       LIST_TYPE DAFNY_AST_EXP_TYPE x_5_x1_5_ v2_5 ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_4_x1_6_ v2_6 ∧
       LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) x_3_x1_7_ v2_7 ∧
       LIST_TYPE DAFNY_AST_EXP_TYPE x_2_x1_8_ v2_8 ∧ DAFNY_AST_STATEMENT_TYPE x_1_x1_9_ v2_9) ∧
  ∀x_16_x2_1_ x_15_x2_2_ x_14_x2_3_ x_13_x2_4_ x_12_x2_5_ x_11_x2_6_ x_10_x2_7_ v.
    DAFNY_AST_MEMBER_DECL_TYPE (Function x_16_x2_1_ x_15_x2_2_ x_14_x2_3_ x_13_x2_4_ x_12_x2_5_ x_11_x2_6_ x_10_x2_7_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7.
      v = Conv (SOME (TypeStamp «Function» 49 1)) [v1_1; v1_2; v1_3; v1_4; v1_5; v1_6; v1_7] ∧
      STRING_TYPE x_16_x2_1_ v1_1 ∧ LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) x_15_x2_2_ v1_2 ∧
      DAFNY_AST_TYPE_TYPE x_14_x2_3_ v1_3 ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_13_x2_4_ v1_4 ∧
      LIST_TYPE DAFNY_AST_EXP_TYPE x_12_x2_5_ v1_5 ∧ LIST_TYPE DAFNY_AST_EXP_TYPE x_11_x2_6_ v1_6 ∧
      DAFNY_AST_EXP_TYPE x_10_x2_7_ v1_7 -/
def DAFNY_AST_MEMBER_DECL_TYPE : member_decl → semanticPrimitives.v → Prop
  | member_decl.Method x_9_x1_1_ x_8_x1_2_ x_7_x1_3_ x_6_x1_4_ x_5_x1_5_ x_4_x1_6_ x_3_x1_7_ x_2_x1_8_ x_1_x1_9_, v =>
    ∃ v2_1 v2_2 v2_3 v2_4 v2_5 v2_6 v2_7 v2_8 v2_9,
      v = Conv (some (TypeStamp (implode (lit "Method")) 49 0)) [v2_1, v2_2, v2_3, v2_4, v2_5, v2_6, v2_7, v2_8, v2_9] ∧
        STRING_TYPE x_9_x1_1_ v2_1 ∧
          LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) x_8_x1_2_ v2_2 ∧
            LIST_TYPE DAFNY_AST_EXP_TYPE x_7_x1_3_ v2_3 ∧
              LIST_TYPE DAFNY_AST_EXP_TYPE x_6_x1_4_ v2_4 ∧
                LIST_TYPE DAFNY_AST_EXP_TYPE x_5_x1_5_ v2_5 ∧
                  LIST_TYPE DAFNY_AST_EXP_TYPE x_4_x1_6_ v2_6 ∧
                    LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) x_3_x1_7_ v2_7 ∧
                      LIST_TYPE DAFNY_AST_EXP_TYPE x_2_x1_8_ v2_8 ∧ DAFNY_AST_STATEMENT_TYPE x_1_x1_9_ v2_9
  | member_decl.Function x_16_x2_1_ x_15_x2_2_ x_14_x2_3_ x_13_x2_4_ x_12_x2_5_ x_11_x2_6_ x_10_x2_7_, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5 v1_6 v1_7,
      v = Conv (some (TypeStamp (implode (lit "Function")) 49 1)) [v1_1, v1_2, v1_3, v1_4, v1_5, v1_6, v1_7] ∧
        STRING_TYPE x_16_x2_1_ v1_1 ∧
          LIST_TYPE (PAIR_TYPE STRING_TYPE DAFNY_AST_TYPE_TYPE) x_15_x2_2_ v1_2 ∧
            DAFNY_AST_TYPE_TYPE x_14_x2_3_ v1_3 ∧
              LIST_TYPE DAFNY_AST_EXP_TYPE x_13_x2_4_ v1_4 ∧
                LIST_TYPE DAFNY_AST_EXP_TYPE x_12_x2_5_ v1_5 ∧
                  LIST_TYPE DAFNY_AST_EXP_TYPE x_11_x2_6_ v1_6 ∧ DAFNY_AST_EXP_TYPE x_10_x2_7_ v1_7

/- HOL4: ∀x_1_x1_1_ v.
    DAFNY_AST_PROGRAM_TYPE (Program x_1_x1_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Program» 50 0)) [v1_1] ∧ LIST_TYPE DAFNY_AST_MEMBER_DECL_TYPE x_1_x1_1_ v1_1 -/
def DAFNY_AST_PROGRAM_TYPE : program → semanticPrimitives.v → Prop
  | program.Program x_1_x1_1_, v =>
    ∃ v1_1,
      v = Conv (some (TypeStamp (implode (lit "Program")) 50 0)) [v1_1] ∧
        LIST_TYPE DAFNY_AST_MEMBER_DECL_TYPE x_1_x1_1_ v1_1

end dafny_astProg
