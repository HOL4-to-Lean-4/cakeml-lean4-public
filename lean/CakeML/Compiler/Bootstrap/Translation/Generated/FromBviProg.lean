import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.FromBviProg
import CakeML.Compiler.Bootstrap.Translation.FromDataProg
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
import CakeML.Prelude.WordShifts
import CakeML.Prelude.Words
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Compiler.Bootstrap.Translation.Generated.FromDataProg10
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_bviProg
open HOL
open ast (Andalso App Arith BoolT Compare Con Equality Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar RoundDown Strlen Test arith div_round exp lop op opb pat prim_type test)
open from_dataProg (from_dataProg_env_241)
open ml_prog (empty_env init_env merge_env write write_mod)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env v)

/- HOL4: datalang_op_space_reset_v =
  Closure (merge_env empty_env (merge_env from_dataProg_env_241 init_env)) «v33»
    (Mat (Var (Short «v33»))
       [(Pcon (SOME (Long «explorerProg» (Short «Label»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v2»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pvar «v6»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v3»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Add_2»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Sub_2»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Mult»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Div_2»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Mod»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Less_2»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Lesseq»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Greater_1»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Greatereq»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Issmallnum»))) [Pvar «v4»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Smallnum»))) [Pvar «v5»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pvar «v20»],
         Mat (Var (Short «v20»))
           [(Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v8»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Elemat»))) [Pvar «v9»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v11»; Pvar «v10»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Leneq_1»))) [Pvar «v12»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v13»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Lengthblock»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Booltest»))) [Pvar «v14»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boolnot»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckblock»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v15»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v16»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Listappend»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v17»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Equal_2»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Polycompare»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Ptrequal»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Equalconst»))) [Pvar «v18»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Build»))) [Pvar «v19»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «explorerProg» (Short «Globop»))) [Pvar «v21»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pvar «v31»],
         Mat (Var (Short «v31»))
           [(Pcon (SOME (Long «explorerProg» (Short «Ref»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Update»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «El_1»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Length»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Lengthbyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Refbyte»))) [Pvar «v22»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Refarray»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Scanbyte»))) [Pvar «v23»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Derefbyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Updatebyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Derefbit»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Updatebit»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Concatbytevec»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Copyword»))) [Pvar «v24»],Var (Short «v24»));
            (Pcon (SOME (Long «explorerProg» (Short «Copybyte»))) [Pvar «v25»],Var (Short «v25»));
            (Pcon (SOME (Long «explorerProg» (Short «Fromlistbyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tolistbyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Lengthbytevec»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Derefbytevec»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Stringcmp»))) [Pvar «v27»; Pvar «v26»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Xorbyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckarray»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckbit»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckbyte»))) [Pvar «v28»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Mutcons»))) [Pvar «v30»; Pvar «v29»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Updatecons»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Finalisecons»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Configgc»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Thunkop»))) [Pvar «v32»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def datalang_op_space_reset_v : v :=
  Closure (merge_env empty_env (merge_env from_dataProg_env_241 init_env)) (implode (lit "v33"))
    (Mat (Ident («namespace».Short (implode (lit "v33"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v2"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pvar (implode (lit "v6"))],
          Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                  [Pvar (implode (lit "v3"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lesseq")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greater_1")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greatereq")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Issmallnum")))))
                  [Pvar (implode (lit "v4"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smallnum")))))
                  [Pvar (implode (lit "v5"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pvar (implode (lit "v20"))],
          Mat (Ident («namespace».Short (implode (lit "v20"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                  [Pvar (implode (lit "v8"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                  [Pvar (implode (lit "v9"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq_1")))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                  [Pvar (implode (lit "v12"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                  [Pvar (implode (lit "v13"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthblock")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Booltest")))))
                  [Pvar (implode (lit "v14"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Boolnot")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckblock")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Consextend")))))
                  [Pvar (implode (lit "v15"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                  [Pvar (implode (lit "v16"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                  [Pvar (implode (lit "v17"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Polycompare")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ptrequal")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equalconst")))))
                  [Pvar (implode (lit "v18"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                  [Pvar (implode (lit "v19"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pvar (implode (lit "v21"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pvar (implode (lit "v31"))],
          Mat (Ident («namespace».Short (implode (lit "v31"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ref")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Update")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El_1")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Length")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthbyte")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refbyte")))))
                  [Pvar (implode (lit "v22"))],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refarray")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Scanbyte")))))
                  [Pvar (implode (lit "v23"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbyte")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebyte")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbit")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebit")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Concatbytevec")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copyword")))))
                  [Pvar (implode (lit "v24"))],
                Ident («namespace».Short (implode (lit "v24")))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copybyte")))))
                  [Pvar (implode (lit "v25"))],
                Ident («namespace».Short (implode (lit "v25")))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Fromlistbyte")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tolistbyte")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Lengthbytevec")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Derefbytevec")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Stringcmp")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xorbyte")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckarray")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckbit")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckbyte")))))
                  [Pvar (implode (lit "v28"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mutcons")))))
                  [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatecons")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Finalisecons")))))
                  [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Configgc")))))
                  [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v32"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_bviProg_env = write «datalang_op_space_reset» datalang_op_space_reset_v empty_env -/
def from_bviProg_env : sem_env v :=
  write (implode (lit "datalang_op_space_reset")) datalang_op_space_reset_v empty_env

/- HOL4: datalang_op_requires_names_v =
  Closure (merge_env from_bviProg_env (merge_env from_dataProg_env_241 init_env)) «v37»
    (Log Orelse (App Opapp [Var (Short «datalang_op_space_reset»); Var (Short «v37»)])
       (Mat (Var (Short «v37»))
          [(Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v3»],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Copyword»))) [Pvar «v9»]],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Copybyte»))) [Pvar «v12»]],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Intop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Smallnum»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Smalldiv»))) []]],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Intop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Smallnum»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Smallmod»))) []]],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Scanbyte»))) [Pvar «v21»]],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Xorbyte»))) []],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Stringcmp»))) [Pvar «v32»; Pvar «v31»]],
            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pvar «v36»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])) -/
def datalang_op_requires_names_v : v :=
  Closure (merge_env from_bviProg_env (merge_env from_dataProg_env_241 init_env)) (implode (lit "v37"))
    (Log Orelse
      (App Opapp
        [Ident («namespace».Short (implode (lit "datalang_op_space_reset"))),
          Ident («namespace».Short (implode (lit "v37")))])
      (Mat (Ident («namespace».Short (implode (lit "v37"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
              [Pvar (implode (lit "v3"))],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
              [],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copyword")))))
                  [Pvar (implode (lit "v9"))]],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copybyte")))))
                  [Pvar (implode (lit "v12"))]],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
              [Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smallnum")))))
                  [Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Smalldiv")))))
                      []]],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
              [Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Smallnum")))))
                  [Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Smallmod")))))
                      []]],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Scanbyte")))))
                  [Pvar (implode (lit "v21"))]],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xorbyte")))))
                  []],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Stringcmp")))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))]],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pvar (implode (lit "v36")),
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))

/- HOL4: from_bviProg_env_0 = write «datalang_op_requires_names» datalang_op_requires_names_v from_bviProg_env -/
def from_bviProg_env_0 : sem_env v :=
  write (implode (lit "datalang_op_requires_names")) datalang_op_requires_names_v from_bviProg_env

/- HOL4: misc_any_el_v =
  Recclosure (merge_env from_bviProg_env_0 (merge_env from_dataProg_env_241 init_env))
    [(«misc_any_el»,«v4»,
      Fun «v5»
        (Fun «v3»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Var (Short «v2»))
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «misc_any_el»); App (Arith Sub IntT) [Var (Short «v4»); Lit (IntLit 1)]];
                         Var (Short «v1»)]; Var (Short «v3»)]))])))] «misc_any_el» -/
def misc_any_el_v : v :=
  Recclosure (merge_env from_bviProg_env_0 (merge_env from_dataProg_env_241 init_env))
    [(implode (lit "misc_any_el"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v3"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v3")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                    (Ident («namespace».Short (implode (lit "v2"))))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "misc_any_el"))),
                                App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]],
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v3")))]))])))]
    (implode (lit "misc_any_el"))

/- HOL4: from_bviProg_env_1 = write «misc_any_el» misc_any_el_v from_bviProg_env_0 -/
def from_bviProg_env_1 : sem_env v := write (implode (lit "misc_any_el")) misc_any_el_v from_bviProg_env_0

/- HOL4: datalang_mk_ticks_v =
  Closure (merge_env from_bviProg_env_1 (merge_env from_dataProg_env_241 init_env)) «v3»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «funpow»);
                 Fun «v1»
                   (Con (SOME (Long «explorerProg» (Short «Seq»)))
                      [Con (SOME (Long «explorerProg» (Short «Tick_1»))) []; Var (Short «v1»)])]; Var (Short «v3»)];
           Var (Short «v2»)])) -/
def datalang_mk_ticks_v : v :=
  Closure (merge_env from_bviProg_env_1 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "funpow"))),
                  Fun (implode (lit "v1"))
                    (Con
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Seq")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tick_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v1")))])],
              Ident («namespace».Short (implode (lit "v3")))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_bviProg_env_2 = write «datalang_mk_ticks» datalang_mk_ticks_v from_bviProg_env_1 -/
def from_bviProg_env_2 : sem_env v :=
  write (implode (lit "datalang_mk_ticks")) datalang_mk_ticks_v from_bviProg_env_1

/- HOL4: data_space_num_size_v =
  Recclosure (merge_env from_bviProg_env_2 (merge_env from_dataProg_env_241 init_env))
    [(«data_space_num_size»,«v1»,
      If
        (App (Test (Compare Lt) IntT)
           [Var (Short «v1»); App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Lit (IntLit 32)]])
        (Lit (IntLit 2))
        (App (Arith Add IntT)
           [Lit (IntLit 1);
            App Opapp
              [Var (Short «data_space_num_size»);
               App (Arith (Div RoundDown) IntT)
                 [Var (Short «v1»); App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Lit (IntLit 32)]]]]))]
    «data_space_num_size» -/
def data_space_num_size_v : v :=
  Recclosure (merge_env from_bviProg_env_2 (merge_env from_dataProg_env_241 init_env))
    [(implode (lit "data_space_num_size"), implode (lit "v1"),
        If
          (App (Test (Compare Lt) IntT)
            [Ident («namespace».Short (implode (lit "v1"))),
              App Opapp
                [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                  Lit (IntLit (int_of_num 32))]])
          (Lit (IntLit (int_of_num 2)))
          (App (Arith ast.Add IntT)
            [Lit (IntLit (int_of_num 1)),
              App Opapp
                [Ident («namespace».Short (implode (lit "data_space_num_size"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                          Lit (IntLit (int_of_num 32))]]]]))]
    (implode (lit "data_space_num_size"))

/- HOL4: from_bviProg_env_3 = write «data_space_num_size» data_space_num_size_v from_bviProg_env_2 -/
def from_bviProg_env_3 : sem_env v :=
  write (implode (lit "data_space_num_size")) data_space_num_size_v from_bviProg_env_2

/- HOL4: data_space_part_space_req_v =
  Closure (merge_env from_bviProg_env_3 (merge_env from_dataProg_env_241 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Con_1»))) [Pvar «v3»; Pvar «v2»],
         Let (SOME «v1») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)])
           (If
              (Log Andalso (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                 (App (Arith Not BoolT)
                    [App Opapp [Var (Long «from_dataProg» (Short «backend_common_is_exn_tag»)); Var (Short «v3»)]]))
              (Lit (IntLit 0)) (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)])));
        (Pcon (SOME (Long «explorerProg» (Short «Int_1»))) [Pvar «v4»],
         If
           (App (Test (Compare Lt) IntT)
              [Let (SOME «k») (Var (Short «v4»))
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)));
               App Opapp [App Opapp [Var (Short «exp»); Lit (IntLit 2)]; Lit (IntLit 29)]]) (Lit (IntLit 0))
           (App Opapp
              [Var (Short «data_space_num_size»);
               Let (SOME «k») (Var (Short «v4»))
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                    (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))]));
        (Pcon (SOME (Long «explorerProg» (Short «Str»))) [Pvar «v5»],
         App (Arith Add IntT)
           [App (Arith (Div RoundDown) IntT) [App Strlen [Var (Short «v5»)]; Lit (IntLit 4)]; Lit (IntLit 2)]);
        (Pcon (SOME (Long «explorerProg» (Short «W64»))) [Pvar «v6»],Lit (IntLit 3))]) -/
def data_space_part_space_req_v : v :=
  Closure (merge_env from_bviProg_env_3 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con_1")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Let (some (implode (lit "v1")))
            (App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                Ident («namespace».Short (implode (lit "v2")))])
            (If
              (Log Andalso
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                (App (Arith ast.Not BoolT)
                  [App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_dataProg"))
                            («namespace».Short (implode (lit "backend_common_is_exn_tag")))),
                        Ident («namespace».Short (implode (lit "v3")))]]))
              (Lit (IntLit (int_of_num 0)))
              (App (Arith ast.Add IntT)
                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]))),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
            [Pvar (implode (lit "v4"))],
          If
            (App (Test (Compare Lt) IntT)
              [Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v4"))))
                  (If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (App (Arith ast.Sub IntT)
                      [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                    (Ident («namespace».Short (implode (lit "k"))))),
                App Opapp
                  [App Opapp [Ident («namespace».Short (implode (lit "exp"))), Lit (IntLit (int_of_num 2))],
                    Lit (IntLit (int_of_num 29))]])
            (Lit (IntLit (int_of_num 0)))
            (App Opapp
              [Ident («namespace».Short (implode (lit "data_space_num_size"))),
                Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v4"))))
                  (If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (App (Arith ast.Sub IntT)
                      [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                    (Ident («namespace».Short (implode (lit "k")))))])),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Str")))))
            [Pvar (implode (lit "v5"))],
          App (Arith ast.Add IntT)
            [App (Arith (ast.Div RoundDown) IntT)
                [App Strlen [Ident («namespace».Short (implode (lit "v5")))], Lit (IntLit (int_of_num 4))],
              Lit (IntLit (int_of_num 2))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "W64")))))
            [Pvar (implode (lit "v6"))],
          Lit (IntLit (int_of_num 3)))])

/- HOL4: from_bviProg_env_4 = write «data_space_part_space_req» data_space_part_space_req_v from_bviProg_env_3 -/
def from_bviProg_env_4 : sem_env v :=
  write (implode (lit "data_space_part_space_req")) data_space_part_space_req_v from_bviProg_env_3

/- HOL4: data_space_op_space_req_v =
  Closure (merge_env from_bviProg_env_4 (merge_env from_dataProg_env_241 init_env)) «v46»
    (Fun «v47»
       (Mat (Var (Short «v46»))
          [(Pcon (SOME (Long «explorerProg» (Short «Label»))) [Pvar «v1»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v2»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pvar «v3»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pvar «v18»],
            Mat (Var (Short «v18»))
              [(Pcon (SOME (Long «explorerProg» (Short «Wordopw»))) [Pvar «v5»; Pvar «v4»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Long «Ast» (Short «W8»))) [],Lit (IntLit 0));
                   (Pcon (SOME (Long «Ast» (Short «W64»))) [],Lit (IntLit 3))]);
               (Pcon (SOME (Long «explorerProg» (Short «Wordshift»))) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Long «Ast» (Short «W8»))) [],Lit (IntLit 0));
                   (Pcon (SOME (Long «Ast» (Short «W64»))) [],Lit (IntLit 3))]);
               (Pcon (SOME (Long «explorerProg» (Short «Wordshiftvar»))) [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v10»))
                  [(Pcon (SOME (Long «Ast» (Short «W8»))) [],Lit (IntLit 0));
                   (Pcon (SOME (Long «Ast» (Short «W64»))) [],Lit (IntLit 3))]);
               (Pcon (SOME (Long «explorerProg» (Short «Wordtest»))) [Pvar «v12»; Pvar «v11»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Wordfromint»))) [],Lit (IntLit 3));
               (Pcon (SOME (Long «explorerProg» (Short «Wordtoint»))) [],Lit (IntLit 3));
               (Pcon (SOME (Long «explorerProg» (Short «Wordfromword»))) [Pvar «v13»],
                If (Var (Short «v13»)) (Lit (IntLit 0)) (Lit (IntLit 3)));
               (Pcon (SOME (Long «explorerProg» (Short «Fp_cmp»))) [Pvar «v14»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Fp_uop»))) [Pvar «v15»],Lit (IntLit 3));
               (Pcon (SOME (Long «explorerProg» (Short «Fp_bop»))) [Pvar «v16»],Lit (IntLit 3));
               (Pcon (SOME (Long «explorerProg» (Short «Fp_top»))) [Pvar «v17»],Lit (IntLit 3))]);
           (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pvar «v31»],
            Mat (Var (Short «v31»))
              [(Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v19»],
                If
                  (Log Andalso (App (Test Equal IntT) [Var (Short «v47»); Lit (IntLit 0)])
                     (App (Arith Not BoolT)
                        [App Opapp [Var (Long «from_dataProg» (Short «backend_common_is_exn_tag»)); Var (Short «v19»)]]))
                  (Lit (IntLit 0)) (App (Arith Add IntT) [Var (Short «v47»); Lit (IntLit 1)]));
               (Pcon (SOME (Long «explorerProg» (Short «Elemat»))) [Pvar «v20»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v22»; Pvar «v21»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Leneq_1»))) [Pvar «v23»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v24»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Lengthblock»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Booltest»))) [Pvar «v25»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Boolnot»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Boundscheckblock»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v26»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v27»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Listappend»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v28»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Equal_2»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Polycompare»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Ptrequal»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Equalconst»))) [Pvar «v29»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Build»))) [Pvar «v30»],
                App Opapp
                  [Var (Long «List» (Short «sum»));
                   App Opapp
                     [App Opapp [Var (Long «List» (Short «map»)); Var (Short «data_space_part_space_req»)];
                      Var (Short «v30»)]])]);
           (Pcon (SOME (Long «explorerProg» (Short «Globop»))) [Pvar «v32»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pvar «v42»],
            Mat (Var (Short «v42»))
              [(Pcon (SOME (Long «explorerProg» (Short «Ref»))) [],
                App (Arith Add IntT) [Var (Short «v47»); Lit (IntLit 1)]);
               (Pcon (SOME (Long «explorerProg» (Short «Update»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «El_1»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Length»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Lengthbyte»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Refbyte»))) [Pvar «v33»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Refarray»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Scanbyte»))) [Pvar «v34»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Derefbyte»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Updatebyte»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Derefbit»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Updatebit»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Concatbytevec»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Copyword»))) [Pvar «v35»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Copybyte»))) [Pvar «v36»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Fromlistbyte»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Tolistbyte»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Lengthbytevec»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Derefbytevec»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Stringcmp»))) [Pvar «v38»; Pvar «v37»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Xorbyte»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Boundscheckarray»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Boundscheckbit»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Boundscheckbyte»))) [Pvar «v39»],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Mutcons»))) [Pvar «v41»; Pvar «v40»],
                App (Arith Add IntT) [Var (Short «v47»); Lit (IntLit 1)]);
               (Pcon (SOME (Long «explorerProg» (Short «Updatecons»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Finalisecons»))) [],Lit (IntLit 0));
               (Pcon (SOME (Long «explorerProg» (Short «Configgc»))) [],Lit (IntLit 0))]);
           (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Thunkop»))) [Pvar «v45»],
            Mat (Var (Short «v45»))
              [(Pcon (SOME (Long «Ast» (Short «Allocthunk»))) [Pvar «v43»],
                App (Arith Add IntT) [Var (Short «v47»); Lit (IntLit 1)]);
               (Pcon (SOME (Long «Ast» (Short «Updatethunk»))) [Pvar «v44»],Lit (IntLit 0));
               (Pcon (SOME (Long «Ast» (Short «Forcethunk»))) [],Lit (IntLit 0))])])) -/
def data_space_op_space_req_v : v :=
  Closure (merge_env from_bviProg_env_4 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v46"))
    (Fun (implode (lit "v47"))
      (Mat (Ident («namespace».Short (implode (lit "v46"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
              [Pvar (implode (lit "v1"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
              [Pvar (implode (lit "v2"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
              [Pvar (implode (lit "v3"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
              [Pvar (implode (lit "v18"))],
            Mat (Ident («namespace».Short (implode (lit "v18"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordopw")))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                        Lit (IntLit (int_of_num 0))),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                          [],
                        Lit (IntLit (int_of_num 3)))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordshift")))))
                    [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                        Lit (IntLit (int_of_num 0))),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                          [],
                        Lit (IntLit (int_of_num 3)))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Wordshiftvar")))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                        Lit (IntLit (int_of_num 0))),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                          [],
                        Lit (IntLit (int_of_num 3)))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordtest")))))
                    [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Wordfromint")))))
                    [],
                  Lit (IntLit (int_of_num 3))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordtoint")))))
                    [],
                  Lit (IntLit (int_of_num 3))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Wordfromword")))))
                    [Pvar (implode (lit "v13"))],
                  If (Ident («namespace».Short (implode (lit "v13")))) (Lit (IntLit (int_of_num 0)))
                    (Lit (IntLit (int_of_num 3)))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_cmp")))))
                    [Pvar (implode (lit "v14"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_uop")))))
                    [Pvar (implode (lit "v15"))],
                  Lit (IntLit (int_of_num 3))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_bop")))))
                    [Pvar (implode (lit "v16"))],
                  Lit (IntLit (int_of_num 3))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_top")))))
                    [Pvar (implode (lit "v17"))],
                  Lit (IntLit (int_of_num 3)))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
              [Pvar (implode (lit "v31"))],
            Mat (Ident («namespace».Short (implode (lit "v31"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Pvar (implode (lit "v19"))],
                  If
                    (Log Andalso
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v47"))), Lit (IntLit (int_of_num 0))])
                      (App (Arith ast.Not BoolT)
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_dataProg"))
                                  («namespace».Short (implode (lit "backend_common_is_exn_tag")))),
                              Ident («namespace».Short (implode (lit "v19")))]]))
                    (Lit (IntLit (int_of_num 0)))
                    (App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v47"))), Lit (IntLit (int_of_num 1))])),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                    [Pvar (implode (lit "v20"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Tagleneq_1")))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                    [Pvar (implode (lit "v23"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                    [Pvar (implode (lit "v24"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Lengthblock")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Booltest")))))
                    [Pvar (implode (lit "v25"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Boolnot")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckblock")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Consextend")))))
                    [Pvar (implode (lit "v26"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                    [Pvar (implode (lit "v27"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Listappend")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                    [Pvar (implode (lit "v28"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Polycompare")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ptrequal")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Equalconst")))))
                    [Pvar (implode (lit "v29"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                    [Pvar (implode (lit "v30"))],
                  App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "sum")))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "data_space_part_space_req")))],
                          Ident («namespace».Short (implode (lit "v30")))]])]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
              [Pvar (implode (lit "v32"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Pvar (implode (lit "v42"))],
            Mat (Ident («namespace».Short (implode (lit "v42"))))
              [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ref")))))
                    [],
                  App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v47"))), Lit (IntLit (int_of_num 1))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Update")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El_1")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Length")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Lengthbyte")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refbyte")))))
                    [Pvar (implode (lit "v33"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refarray")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Scanbyte")))))
                    [Pvar (implode (lit "v34"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbyte")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Updatebyte")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbit")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebit")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Concatbytevec")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copyword")))))
                    [Pvar (implode (lit "v35"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copybyte")))))
                    [Pvar (implode (lit "v36"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Fromlistbyte")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Tolistbyte")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Lengthbytevec")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Derefbytevec")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Stringcmp")))))
                    [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xorbyte")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckarray")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckbit")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Boundscheckbyte")))))
                    [Pvar (implode (lit "v39"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mutcons")))))
                    [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                  App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v47"))), Lit (IntLit (int_of_num 1))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Updatecons")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Finalisecons")))))
                    [],
                  Lit (IntLit (int_of_num 0))),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Configgc")))))
                    [],
                  Lit (IntLit (int_of_num 0)))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
              [],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
              [Pvar (implode (lit "v45"))],
            Mat (Ident («namespace».Short (implode (lit "v45"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Allocthunk")))))
                    [Pvar (implode (lit "v43"))],
                  App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v47"))), Lit (IntLit (int_of_num 1))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Updatethunk")))))
                    [Pvar (implode (lit "v44"))],
                  Lit (IntLit (int_of_num 0))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Forcethunk")))))
                    [],
                  Lit (IntLit (int_of_num 0)))])]))

/- HOL4: from_bviProg_env_5 = write «data_space_op_space_req» data_space_op_space_req_v from_bviProg_env_4 -/
def from_bviProg_env_5 : sem_env v :=
  write (implode (lit "data_space_op_space_req")) data_space_op_space_req_v from_bviProg_env_4

/- HOL4: bvi_to_data_iassign_v =
  Closure (merge_env from_bviProg_env_5 (merge_env from_dataProg_env_241 init_env)) «v5»
    (Fun «v6»
       (Fun «v7»
          (Fun «v4»
             (Fun «v3»
                (If (App Opapp [Var (Short «datalang_op_requires_names»); Var (Short «v6»)])
                   (Let (SOME «v1»)
                      (Con (SOME (Short «Some»))
                         [App Opapp
                            [Var (Short «sptree_list_to_num_set»);
                             App ListAppend [App ListAppend [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v3»)]]])
                      (If
                         (App Equality
                            [Var (Short «v6»);
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Greater_1»))) []]])
                         (Con (SOME (Long «explorerProg» (Short «Assign»)))
                            [Var (Short «v5»);
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                             App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v7»)]; Var (Short «v1»)])
                         (If
                            (App Equality
                               [Var (Short «v6»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Greatereq»))) []]])
                            (Con (SOME (Long «explorerProg» (Short «Assign»)))
                               [Var (Short «v5»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Lesseq»))) []];
                                App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v7»)]; Var (Short «v1»)])
                            (Con (SOME (Long «explorerProg» (Short «Assign»)))
                               [Var (Short «v5»); Var (Short «v6»); Var (Short «v7»); Var (Short «v1»)]))))
                   (Let (SOME «v2»)
                      (App Opapp
                         [App Opapp [Var (Short «data_space_op_space_req»); Var (Short «v6»)];
                          App Opapp [Var (Long «List» (Short «length»)); Var (Short «v7»)]])
                      (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
                         (If
                            (App Equality
                               [Var (Short «v6»);
                                Con (SOME (Long «explorerProg» (Short «Wordop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Wordtest»)))
                                     [Con (SOME (Long «Ast» (Short «W8»))) [];
                                      Con (SOME (Long «Ast» (Short «Compare»)))
                                        [Con (SOME (Long «Ast» (Short «Gt»))) []]]]])
                            (Con (SOME (Long «explorerProg» (Short «Assign»)))
                               [Var (Short «v5»);
                                Con (SOME (Long «explorerProg» (Short «Wordop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Wordtest»)))
                                     [Con (SOME (Long «Ast» (Short «W8»))) [];
                                      Con (SOME (Long «Ast» (Short «Compare»)))
                                        [Con (SOME (Long «Ast» (Short «Lt»))) []]]];
                                App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v7»)];
                                Con (SOME (Short «None»)) []])
                            (If
                               (App Equality
                                  [Var (Short «v6»);
                                   Con (SOME (Long «explorerProg» (Short «Wordop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Wordtest»)))
                                        [Con (SOME (Long «Ast» (Short «W8»))) [];
                                         Con (SOME (Long «Ast» (Short «Compare»)))
                                           [Con (SOME (Long «Ast» (Short «Geq»))) []]]]])
                               (Con (SOME (Long «explorerProg» (Short «Assign»)))
                                  [Var (Short «v5»);
                                   Con (SOME (Long «explorerProg» (Short «Wordop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Wordtest»)))
                                        [Con (SOME (Long «Ast» (Short «W8»))) [];
                                         Con (SOME (Long «Ast» (Short «Compare»)))
                                           [Con (SOME (Long «Ast» (Short «Leq»))) []]]];
                                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v7»)];
                                   Con (SOME (Short «None»)) []])
                               (Con (SOME (Long «explorerProg» (Short «Assign»)))
                                  [Var (Short «v5»); Var (Short «v6»); Var (Short «v7»); Con (SOME (Short «None»)) []])))
                         (Con (SOME (Long «explorerProg» (Short «Seq»)))
                            [Con (SOME (Long «explorerProg» (Short «Makespace»)))
                               [Var (Short «v2»);
                                App Opapp
                                  [Var (Short «sptree_list_to_num_set»);
                                   App ListAppend
                                     [App ListAppend [Var (Short «v7»); Var (Short «v4»)]; Var (Short «v3»)]]];
                             Con (SOME (Long «explorerProg» (Short «Assign»)))
                               [Var (Short «v5»); Var (Short «v6»); Var (Short «v7»); Con (SOME (Short «None»)) []]])))))))) -/
def bvi_to_data_iassign_v : v :=
  Closure (merge_env from_bviProg_env_5 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v7"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v3"))
            (If
              (App Opapp
                [Ident («namespace».Short (implode (lit "datalang_op_requires_names"))),
                  Ident («namespace».Short (implode (lit "v6")))])
              (Let (some (implode (lit "v1")))
                (Con (some («namespace».Short (implode (lit "Some"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_list_to_num_set"))),
                        App ListAppend
                          [App ListAppend
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v3")))]]])
                (If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Greater_1")))))
                            []]])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                    [Ident («namespace».Short (implode (lit "v5"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Less_2")))))
                            []],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v6"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Intop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Greatereq")))))
                              []]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                      [Ident («namespace».Short (implode (lit "v5"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Intop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Lesseq")))))
                              []],
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v1")))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                      [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v6"))),
                        Ident («namespace».Short (implode (lit "v7"))),
                        Ident («namespace».Short (implode (lit "v1")))]))))
              (Let (some (implode (lit "v2")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_space_op_space_req"))),
                        Ident («namespace».Short (implode (lit "v6")))],
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v7")))]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                  (If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v6"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Wordop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Wordtest")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Compare")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Gt")))))
                                      []]]]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                      [Ident («namespace».Short (implode (lit "v5"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Wordop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Wordtest")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Compare")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lt")))))
                                      []]]],
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Con (some («namespace».Short (implode (lit "None")))) []])
                    (If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v6"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordtest")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Compare")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Geq")))))
                                        []]]]])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordtest")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Compare")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Leq")))))
                                        []]]],
                          App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Con (some («namespace».Short (implode (lit "None")))) []])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v6"))),
                          Ident («namespace».Short (implode (lit "v7"))),
                          Con (some («namespace».Short (implode (lit "None")))) []])))
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Seq")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Makespace")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_list_to_num_set"))),
                              App ListAppend
                                [App ListAppend
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v3")))]]],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Assign")))))
                        [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v6"))),
                          Ident («namespace».Short (implode (lit "v7"))),
                          Con (some («namespace».Short (implode (lit "None")))) []]]))))))))

/- HOL4: from_bviProg_env_6 = write «bvi_to_data_iassign» bvi_to_data_iassign_v from_bviProg_env_5 -/
def from_bviProg_env_6 : sem_env v :=
  write (implode (lit "bvi_to_data_iassign")) bvi_to_data_iassign_v from_bviProg_env_5

/- HOL4: bvi_to_data_compile_v =
  Recclosure (merge_env from_bviProg_env_6 (merge_env from_dataProg_env_241 init_env))
    [(«bvi_to_data_compile»,«v119»,
      Fun «v120»
        (Fun «v121»
           (Fun «v122»
              (Fun «v123»
                 (Mat (Var (Short «v123»))
                    [(Pcon (SOME (Short «[]»)) [],
                      Con NONE
                        [Con (SOME (Long «explorerProg» (Short «Skip_1»))) [];
                         Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v119»)]]);
                     (Pcon (SOME (Short «::»)) [Pvar «v118»; Pvar «v117»],
                      Mat (Var (Short «v117»))
                        [(Pcon (SOME (Short «[]»)) [],
                          Mat (Var (Short «v118»))
                            [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v2»],
                              Let (SOME «v1»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «misc_any_el»); Var (Short «v2»)]; Var (Short «v120»)];
                                    Lit (IntLit 0)])
                                (If (Var (Short «v121»))
                                   (Con NONE
                                      [Con (SOME (Long «explorerProg» (Short «Return_1»)))
                                         [Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]];
                                       Con NONE
                                         [Con (SOME (Short «::»)) [Var (Short «v119»); Con (SOME (Short «[]»)) []];
                                          App (Arith Add IntT) [Var (Short «v119»); Lit (IntLit 1)]]])
                                   (Con NONE
                                      [Con (SOME (Long «explorerProg» (Short «Skip_1»))) [];
                                       Con NONE
                                         [Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []];
                                          App Opapp
                                            [App Opapp [Var (Short «max»); Var (Short «v119»)];
                                             App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]]])));
                             (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
                              Let (SOME «v17»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                             Var (Short «v120»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                       Var (Short «v122»)];
                                    Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]])
                                (Mat (Var (Short «v17»))
                                   [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                                     Mat (Var (Short «v15»))
                                       [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                         Let (SOME «v12»)
                                           (App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v13»)];
                                                        Var (Short «v120»)]; Var (Short «v121»)]; Var (Short «v122»)];
                                               Con (SOME (Short «::»)) [Var (Short «v19»); Con (SOME (Short «[]»)) []]])
                                           (Mat (Var (Short «v12»))
                                              [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                                Mat (Var (Short «v10»))
                                                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                                    Let (SOME «v7»)
                                                      (App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [App Opapp
                                                                  [App Opapp
                                                                     [Var (Short «bvi_to_data_compile»);
                                                                      Var (Short «v8»)]; Var (Short «v120»)];
                                                                Var (Short «v121»)]; Var (Short «v122»)];
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v18»); Con (SOME (Short «[]»)) []]])
                                                      (Mat (Var (Short «v7»))
                                                         [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                                           Mat (Var (Short «v5»))
                                                             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                               If (Var (Short «v121»))
                                                                 (Con NONE
                                                                    [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                                       [Var (Short «v16»);
                                                                        Con (SOME (Long «explorerProg» (Short «If_1»)))
                                                                          [App Opapp
                                                                             [Var (Long «List» (Short «hd»));
                                                                              Var (Short «v14»)]; Var (Short «v11»);
                                                                           Var (Short «v6»)]];
                                                                     Con NONE
                                                                       [Con (SOME (Short «::»))
                                                                          [Var (Short «v3»); Con (SOME (Short «[]»)) []];
                                                                        App (Arith Add IntT)
                                                                          [Var (Short «v3»); Lit (IntLit 1)]]])
                                                                 (Con NONE
                                                                    [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                                       [Var (Short «v16»);
                                                                        Con (SOME (Long «explorerProg» (Short «If_1»)))
                                                                          [App Opapp
                                                                             [Var (Long «List» (Short «hd»));
                                                                              Var (Short «v14»)];
                                                                           Con
                                                                             (SOME (Long «explorerProg» (Short «Seq»)))
                                                                             [Var (Short «v11»);
                                                                              Con
                                                                                (SOME
                                                                                   (Long «explorerProg» (Short «Move»)))
                                                                                [Var (Short «v3»);
                                                                                 App Opapp
                                                                                   [Var (Long «List» (Short «hd»));
                                                                                    Var (Short «v9»)]]];
                                                                           Con
                                                                             (SOME (Long «explorerProg» (Short «Seq»)))
                                                                             [Var (Short «v6»);
                                                                              Con
                                                                                (SOME
                                                                                   (Long «explorerProg» (Short «Move»)))
                                                                                [Var (Short «v3»);
                                                                                 App Opapp
                                                                                   [Var (Long «List» (Short «hd»));
                                                                                    Var (Short «v4»)]]]]];
                                                                     Con NONE
                                                                       [Con (SOME (Short «::»))
                                                                          [Var (Short «v3»); Con (SOME (Short «[]»)) []];
                                                                        App (Arith Add IntT)
                                                                          [Var (Short «v3»); Lit (IntLit 1)]]]))])]))])]))])]));
                             (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v32»; Pvar «v31»],
                              Let (SOME «v30»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                             Var (Short «v120»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                       Var (Short «v122»)]; Var (Short «v32»)])
                                (Mat (Var (Short «v30»))
                                   [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                                     Mat (Var (Short «v28»))
                                       [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                                         Let (SOME «v25»)
                                           (App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v26»)];
                                                        App ListAppend [Var (Short «v27»); Var (Short «v120»)]];
                                                     Var (Short «v121»)]; Var (Short «v122»)];
                                               Con (SOME (Short «::»)) [Var (Short «v31»); Con (SOME (Short «[]»)) []]])
                                           (Mat (Var (Short «v25»))
                                              [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                                Mat (Var (Short «v23»))
                                                  [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                                    Con NONE
                                                      [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                         [Var (Short «v29»); Var (Short «v24»)];
                                                       Con NONE [Var (Short «v22»); Var (Short «v21»)]])])]))])]));
                             (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v38»],
                              Let (SOME «v37»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                             Var (Short «v120»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                       Var (Short «v122»)];
                                    Con (SOME (Short «::»)) [Var (Short «v38»); Con (SOME (Short «[]»)) []]])
                                (Mat (Var (Short «v37»))
                                   [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                                     Mat (Var (Short «v35»))
                                       [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                         Con NONE
                                           [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                              [Var (Short «v36»);
                                               Con (SOME (Long «explorerProg» (Short «Raise_1»)))
                                                 [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v34»)]]];
                                            Con NONE [Var (Short «v34»); Var (Short «v33»)]])])]));
                             (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v44»],
                              Let (SOME «v43»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                             Var (Short «v120»)]; Var (Short «v121»)]; Var (Short «v122»)];
                                    Con (SOME (Short «::»)) [Var (Short «v44»); Con (SOME (Short «[]»)) []]])
                                (Mat (Var (Short «v43»))
                                   [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                                     Mat (Var (Short «v41»))
                                       [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                         Con NONE
                                           [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                              [Con (SOME (Long «explorerProg» (Short «Tick_1»))) []; Var (Short «v42»)];
                                            Con NONE [Var (Short «v40»); Var (Short «v39»)]])])]));
                             (Pcon (SOME (Long «explorerProg» (Short «Call_3»)))
                                [Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»],
                              Mat (Var (Short «v64»))
                                [(Pcon (SOME (Short «None»)) [],
                                  Let (SOME «v50»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                                 Var (Short «v120»)];
                                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                           Var (Short «v122»)]; Var (Short «v65»)])
                                    (Mat (Var (Short «v50»))
                                       [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                                         Mat (Var (Short «v48»))
                                           [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                             Let (SOME «v45»)
                                               (If (Var (Short «v121»)) (Con (SOME (Short «None»)) [])
                                                  (Con (SOME (Short «Some»))
                                                     [Con NONE
                                                        [Con (SOME (Short «::»))
                                                           [Var (Short «v46»); Con (SOME (Short «[]»)) []];
                                                         App Opapp
                                                           [Var (Short «sptree_list_to_num_set»);
                                                            App ListAppend [Var (Short «v122»); Var (Short «v120»)]]]]))
                                               (Con NONE
                                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                     [Var (Short «v49»);
                                                      App Opapp
                                                        [App Opapp [Var (Short «datalang_mk_ticks»); Var (Short «v67»)];
                                                         Con (SOME (Long «explorerProg» (Short «Call_1»)))
                                                           [Var (Short «v45»); Var (Short «v66»); Var (Short «v47»);
                                                            Con (SOME (Short «None»)) []]]];
                                                   Con NONE
                                                     [Con (SOME (Short «::»))
                                                        [Var (Short «v46»); Con (SOME (Short «[]»)) []];
                                                      App (Arith Add IntT) [Var (Short «v46»); Lit (IntLit 1)]]]))])]));
                                 (Pcon (SOME (Short «Some»)) [Pvar «v63»],
                                  Let (SOME «v62»)
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                                 Var (Short «v120»)];
                                              App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                           Var (Short «v122»)]; Var (Short «v65»)])
                                    (Mat (Var (Short «v62»))
                                       [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                                         Mat (Var (Short «v60»))
                                           [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                                             Let (SOME «v57»)
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [App Opapp
                                                              [Var (Short «bvi_to_data_compile»);
                                                               App (Arith Add IntT) [Var (Short «v58»); Lit (IntLit 1)]];
                                                            Con (SOME (Short «::»))
                                                              [Var (Short «v58»); Var (Short «v120»)]];
                                                         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                                      Var (Short «v122»)];
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v63»); Con (SOME (Short «[]»)) []]])
                                               (Mat (Var (Short «v57»))
                                                  [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                                                    Mat (Var (Short «v55»))
                                                      [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                                        Let (SOME «v52»)
                                                          (Con (SOME (Short «Some»))
                                                             [Con NONE
                                                                [Con (SOME (Short «::»))
                                                                   [Var (Short «v53»); Con (SOME (Short «[]»)) []];
                                                                 App Opapp
                                                                   [Var (Short «sptree_list_to_num_set»);
                                                                    App ListAppend
                                                                      [Var (Short «v122»); Var (Short «v120»)]]]])
                                                          (Let (SOME «v51»)
                                                             (If (Var (Short «v121»))
                                                                (Con (SOME (Long «explorerProg» (Short «Return_1»)))
                                                                   [Con (SOME (Short «::»))
                                                                      [Var (Short «v53»); Con (SOME (Short «[]»)) []]])
                                                                (Con (SOME (Long «explorerProg» (Short «Skip_1»))) []))
                                                             (Con NONE
                                                                [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                                   [Var (Short «v61»);
                                                                    App Opapp
                                                                      [App Opapp
                                                                         [Var (Short «datalang_mk_ticks»);
                                                                          Var (Short «v67»)];
                                                                       Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                                         [Con
                                                                            (SOME (Long «explorerProg» (Short «Call_1»)))
                                                                            [Var (Short «v52»); Var (Short «v66»);
                                                                             Var (Short «v59»);
                                                                             Con (SOME (Short «Some»))
                                                                               [Con NONE
                                                                                  [Var (Short «v58»);
                                                                                   Con
                                                                                     (SOME
                                                                                        (Long «explorerProg»
                                                                                           (Short «Seq»)))
                                                                                     [Var (Short «v56»);
                                                                                      Con
                                                                                        (SOME
                                                                                           (Long «explorerProg»
                                                                                              (Short «Move»)))
                                                                                        [Var (Short «v53»);
                                                                                         App Opapp
                                                                                           [Var
                                                                                              (Long «List» (Short «hd»));
                                                                                            Var (Short «v54»)]]]]]];
                                                                          Var (Short «v51»)]]];
                                                                 Con NONE
                                                                   [Con (SOME (Short «::»))
                                                                      [Var (Short «v53»); Con (SOME (Short «[]»)) []];
                                                                    App (Arith Add IntT)
                                                                      [Var (Short «v53»); Lit (IntLit 1)]]])))])]))])]))]);
                             (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v71»; Pvar «v70»],
                              Let (SOME «v69»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «misc_any_el»); Var (Short «v70»)]; Var (Short «v120»)];
                                    Lit (IntLit 0)])
                                (Let (SOME «v68»)
                                   (If (Var (Short «v121»)) (Con (SOME (Short «None»)) [])
                                      (Con (SOME (Short «Some»))
                                         [Con NONE
                                            [Var (Short «v119»);
                                             App Opapp
                                               [Var (Short «sptree_list_to_num_set»);
                                                App ListAppend [Var (Short «v122»); Var (Short «v120»)]]]]))
                                   (Con NONE
                                      [Con (SOME (Long «explorerProg» (Short «Force»)))
                                         [Var (Short «v68»); Var (Short «v71»); Var (Short «v69»)];
                                       Con NONE
                                         [Con (SOME (Short «::»)) [Var (Short «v119»); Con (SOME (Short «[]»)) []];
                                          App Opapp
                                            [App Opapp
                                               [Var (Short «max»);
                                                App (Arith Add IntT) [Var (Short «v119»); Lit (IntLit 1)]];
                                             App (Arith Add IntT) [Var (Short «v69»); Lit (IntLit 1)]]]])));
                             (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v79»; Pvar «v78»],
                              Let (SOME «v77»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                             Var (Short «v120»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                       Var (Short «v122»)]; Var (Short «v78»)])
                                (Mat (Var (Short «v77»))
                                   [(Pcon NONE [Pvar «v76»; Pvar «v75»],
                                     Mat (Var (Short «v75»))
                                       [(Pcon NONE [Pvar «v74»; Pvar «v73»],
                                         Let (SOME «v72»)
                                           (Con (SOME (Long «explorerProg» (Short «Seq»)))
                                              [Var (Short «v76»);
                                               App Opapp
                                                 [App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «bvi_to_data_iassign»); Var (Short «v73»)];
                                                           Var (Short «v79»)];
                                                        App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v74»)]];
                                                     Var (Short «v122»)]; Var (Short «v120»)]])
                                           (Con NONE
                                              [If (Var (Short «v121»))
                                                 (Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                    [Var (Short «v72»);
                                                     Con (SOME (Long «explorerProg» (Short «Return_1»)))
                                                       [Con (SOME (Short «::»))
                                                          [Var (Short «v73»); Con (SOME (Short «[]»)) []]]])
                                                 (Var (Short «v72»));
                                               Con NONE
                                                 [Con (SOME (Short «::»))
                                                    [Var (Short «v73»); Con (SOME (Short «[]»)) []];
                                                  App (Arith Add IntT) [Var (Short «v73»); Lit (IntLit 1)]]]))])]));
                             (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
                                [Pvar «v98»; Pvar «v97»; Pvar «v96»; Pvar «v95»; Pvar «v94»],
                              Let (SOME «v93»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                             Var (Short «v120»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                       Var (Short «v122»)]; Var (Short «v95»)])
                                (Mat (Var (Short «v93»))
                                   [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                                     Mat (Var (Short «v91»))
                                       [(Pcon NONE [Pvar «v90»; Pvar «v89»],
                                         If
                                           (App Equality
                                              [Var (Short «v94»);
                                               Con (SOME (Long «explorerProg» (Short «Return_2»)))
                                                 [App Opapp
                                                    [App Opapp
                                                       [Var (Long «List» (Short «genlist»));
                                                        Fun «v80»
                                                          (Con (SOME (Long «explorerProg» (Short «Var_2»)))
                                                             [Var (Short «v80»)])]; Var (Short «v98»)]]])
                                           (Con NONE
                                              [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                 [Var (Short «v92»);
                                                  App Opapp
                                                    [App Opapp [Var (Short «datalang_mk_ticks»); Var (Short «v97»)];
                                                     Con (SOME (Long «explorerProg» (Short «Call_1»)))
                                                       [Con (SOME (Short «None»)) [];
                                                        Con (SOME (Short «Some»)) [Var (Short «v96»)];
                                                        Var (Short «v90»); Con (SOME (Short «None»)) []]]];
                                               Con NONE
                                                 [Con (SOME (Short «::»))
                                                    [Var (Short «v89»); Con (SOME (Short «[]»)) []];
                                                  App (Arith Add IntT) [Var (Short «v89»); Lit (IntLit 1)]]])
                                           (Let (SOME «v87»)
                                              (App Opapp
                                                 [App Opapp
                                                    [Var (Long «List» (Short «genlist»));
                                                     Fun «v88»
                                                       (App (Arith Add IntT) [Var (Short «v89»); Var (Short «v88»)])];
                                                  Var (Short «v98»)])
                                              (Let (SOME «v86»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [Var (Short «bvi_to_data_compile»);
                                                                 App (Arith Add IntT)
                                                                   [Var (Short «v89»); Var (Short «v98»)]];
                                                              App ListAppend [Var (Short «v87»); Var (Short «v120»)]];
                                                           Var (Short «v121»)]; Var (Short «v122»)];
                                                     Con (SOME (Short «::»))
                                                       [Var (Short «v94»); Con (SOME (Short «[]»)) []]])
                                                 (Mat (Var (Short «v86»))
                                                    [(Pcon NONE [Pvar «v85»; Pvar «v84»],
                                                      Mat (Var (Short «v84»))
                                                        [(Pcon NONE [Pvar «v83»; Pvar «v82»],
                                                          Let (SOME «v81»)
                                                            (Con (SOME (Short «Some»))
                                                               [Con NONE
                                                                  [Var (Short «v87»);
                                                                   App Opapp
                                                                     [Var (Short «sptree_list_to_num_set»);
                                                                      App ListAppend
                                                                        [Var (Short «v122»); Var (Short «v120»)]]]])
                                                            (Con NONE
                                                               [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                                     [Var (Short «v92»);
                                                                      App Opapp
                                                                        [App Opapp
                                                                           [Var (Short «datalang_mk_ticks»);
                                                                            Var (Short «v97»)];
                                                                         Con
                                                                           (SOME (Long «explorerProg» (Short «Call_1»)))
                                                                           [Var (Short «v81»);
                                                                            Con (SOME (Short «Some»))
                                                                              [Var (Short «v96»)]; Var (Short «v90»);
                                                                            Con (SOME (Short «None»)) []]]];
                                                                   Var (Short «v85»)];
                                                                Con NONE [Var (Short «v83»); Var (Short «v82»)]]))])]))))])]));
                             (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v104»],
                              Let (SOME «v103»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                             Var (Short «v120»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                       Var (Short «v122»)]; Var (Short «v104»)])
                                (Mat (Var (Short «v103»))
                                   [(Pcon NONE [Pvar «v102»; Pvar «v101»],
                                     Mat (Var (Short «v101»))
                                       [(Pcon NONE [Pvar «v100»; Pvar «v99»],
                                         Con NONE
                                           [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                              [Var (Short «v102»);
                                               Con (SOME (Long «explorerProg» (Short «Return_1»))) [Var (Short «v100»)]];
                                            Con NONE
                                              [Con (SOME (Short «::»)) [Var (Short «v99»); Con (SOME (Short «[]»)) []];
                                               App (Arith Add IntT) [Var (Short «v99»); Lit (IntLit 1)]]])])]))]);
                         (Pcon (SOME (Short «::»)) [Pvar «v116»; Pvar «v115»],
                          Let (SOME «v114»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v119»)];
                                         Var (Short «v120»)];
                                      App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                   Var (Short «v122»)];
                                Con (SOME (Short «::»)) [Var (Short «v118»); Con (SOME (Short «[]»)) []]])
                            (Mat (Var (Short «v114»))
                               [(Pcon NONE [Pvar «v113»; Pvar «v112»],
                                 Mat (Var (Short «v112»))
                                   [(Pcon NONE [Pvar «v111»; Pvar «v110»],
                                     Let (SOME «v109»)
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v110»)];
                                                    Var (Short «v120»)];
                                                 App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                              Con (SOME (Short «::»))
                                                [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v111»)];
                                                 Var (Short «v122»)]];
                                           Con (SOME (Short «::»)) [Var (Short «v116»); Var (Short «v115»)]])
                                       (Mat (Var (Short «v109»))
                                          [(Pcon NONE [Pvar «v108»; Pvar «v107»],
                                            Mat (Var (Short «v107»))
                                              [(Pcon NONE [Pvar «v106»; Pvar «v105»],
                                                Con NONE
                                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                                     [Var (Short «v113»); Var (Short «v108»)];
                                                   Con NONE
                                                     [Con (SOME (Short «::»))
                                                        [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v111»)];
                                                         Var (Short «v106»)]; Var (Short «v105»)]])])]))])]))])])))))]
    «bvi_to_data_compile» -/
def bvi_to_data_compile_v : v :=
  Recclosure (merge_env from_bviProg_env_6 (merge_env from_dataProg_env_241 init_env))
    [(implode (lit "bvi_to_data_compile"), implode (lit "v119"),
        Fun (implode (lit "v120"))
          (Fun (implode (lit "v121"))
            (Fun (implode (lit "v122"))
              (Fun (implode (lit "v123"))
                (Mat (Ident («namespace».Short (implode (lit "v123"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Skip_1")))))
                            [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                              Ident («namespace».Short (implode (lit "v119")))]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                      Mat (Ident («namespace».Short (implode (lit "v117"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Mat (Ident («namespace».Short (implode (lit "v118"))))
                              [(Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_2")))))
                                    [Pvar (implode (lit "v2"))],
                                  Let (some (implode (lit "v1")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "misc_any_el"))),
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v120")))],
                                        Lit (IntLit (int_of_num 0))])
                                    (If (Ident («namespace».Short (implode (lit "v121"))))
                                      (Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Return_1")))))
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v119"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v119"))),
                                                  Lit (IntLit (int_of_num 1))]]])
                                      (Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Skip_1")))))
                                            [],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v1"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "max"))),
                                                      Ident («namespace».Short (implode (lit "v119")))],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v1"))),
                                                      Lit (IntLit (int_of_num 1))]]]]))),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "If_3")))))
                                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                                      Pvar (implode (lit "v18"))],
                                  Let (some (implode (lit "v17")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                        Ident («namespace».Short (implode (lit "v119")))],
                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v122")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                                      [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                          Mat (Ident («namespace».Short (implode (lit "v15"))))
                                            [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                Let (some (implode (lit "v12")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "bvi_to_data_compile"))),
                                                                      Ident («namespace».Short (implode (lit "v13")))],
                                                                  Ident («namespace».Short (implode (lit "v120")))],
                                                              Ident («namespace».Short (implode (lit "v121")))],
                                                          Ident («namespace».Short (implode (lit "v122")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v19"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                  (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v10"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                                              Let (some (implode (lit "v7")))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "bvi_to_data_compile"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v8")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v120")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v121")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v122")))],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v18"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]])
                                                                (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v6")),
                                                                          Pvar (implode (lit "v5"))],
                                                                      Mat
                                                                        (Ident («namespace».Short (implode (lit "v5"))))
                                                                        [(Pcon none
                                                                              [Pvar (implode (lit "v4")),
                                                                                Pvar (implode (lit "v3"))],
                                                                            If
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v121"))))
                                                                              (Con none
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Seq")))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v16"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "If_1")))))
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode (lit "List"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "hd")))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v14")))],
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v11"))),
                                                                                          Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v6")))]],
                                                                                  Con none
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []],
                                                                                      App (Arith ast.Add IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3"))),
                                                                                          Lit
                                                                                            (IntLit (int_of_num 1))]]])
                                                                              (Con none
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Seq")))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v16"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "If_1")))))
                                                                                        [App Opapp
                                                                                            [Ident
                                                                                                («namespace».Long
                                                                                                  (implode (lit "List"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "hd")))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v14")))],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Seq")))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v11"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "explorerProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Move")))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3"))),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "List"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "hd")))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v9")))]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Seq")))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode (lit "v6"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "explorerProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Move")))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v3"))),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "List"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "hd")))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v4")))]]]]],
                                                                                  Con none
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []],
                                                                                      App (Arith ast.Add IntT)
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3"))),
                                                                                          Lit
                                                                                            (IntLit
                                                                                              (int_of_num
                                                                                                1))]]]))])]))])]))])])),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Let_2")))))
                                    [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                  Let (some (implode (lit "v30")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                        Ident («namespace».Short (implode (lit "v119")))],
                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v122")))],
                                        Ident («namespace».Short (implode (lit "v32")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                      [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                          Mat (Ident («namespace».Short (implode (lit "v28"))))
                                            [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                Let (some (implode (lit "v25")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "bvi_to_data_compile"))),
                                                                      Ident («namespace».Short (implode (lit "v26")))],
                                                                  App ListAppend
                                                                    [Ident («namespace».Short (implode (lit "v27"))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v120")))]],
                                                              Ident («namespace».Short (implode (lit "v121")))],
                                                          Ident («namespace».Short (implode (lit "v122")))],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v31"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                  (Mat (Ident («namespace».Short (implode (lit "v25"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v22")),
                                                                  Pvar (implode (lit "v21"))],
                                                              Con none
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Seq")))))
                                                                    [Ident («namespace».Short (implode (lit "v29"))),
                                                                      Ident («namespace».Short (implode (lit "v24")))],
                                                                  Con none
                                                                    [Ident («namespace».Short (implode (lit "v22"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v21")))]])])]))])])),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Raise_3")))))
                                    [Pvar (implode (lit "v38"))],
                                  Let (some (implode (lit "v37")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                        Ident («namespace».Short (implode (lit "v119")))],
                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v122")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v38"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v37"))))
                                      [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                          Mat (Ident («namespace».Short (implode (lit "v35"))))
                                            [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Seq")))))
                                                      [Ident («namespace».Short (implode (lit "v36"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Raise_1")))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "hd")))),
                                                                Ident («namespace».Short (implode (lit "v34")))]]],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v34"))),
                                                        Ident («namespace».Short (implode (lit "v33")))]])])])),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Tick_3")))))
                                    [Pvar (implode (lit "v44"))],
                                  Let (some (implode (lit "v43")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                        Ident («namespace».Short (implode (lit "v119")))],
                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                Ident («namespace».Short (implode (lit "v121")))],
                                            Ident («namespace».Short (implode (lit "v122")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v44"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v43"))))
                                      [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                          Mat (Ident («namespace».Short (implode (lit "v41"))))
                                            [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Seq")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Tick_1")))))
                                                          [],
                                                        Ident («namespace».Short (implode (lit "v42")))],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v40"))),
                                                        Ident («namespace».Short (implode (lit "v39")))]])])])),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Call_3")))))
                                    [Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65")),
                                      Pvar (implode (lit "v64"))],
                                  Mat (Ident («namespace».Short (implode (lit "v64"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Let (some (implode (lit "v50")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvi_to_data_compile"))),
                                                              Ident («namespace».Short (implode (lit "v119")))],
                                                          Ident («namespace».Short (implode (lit "v120")))],
                                                      App (Test (Compare Lt) IntT)
                                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                                  Ident («namespace».Short (implode (lit "v122")))],
                                              Ident («namespace».Short (implode (lit "v65")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v50"))))
                                            [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                                Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Let (some (implode (lit "v45")))
                                                        (If (Ident («namespace».Short (implode (lit "v121"))))
                                                          (Con (some («namespace».Short (implode (lit "None")))) [])
                                                          (Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con none
                                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v46"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_list_to_num_set"))),
                                                                      App ListAppend
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v122"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v120")))]]]]))
                                                        (Con none
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Seq")))))
                                                              [Ident («namespace».Short (implode (lit "v49"))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "datalang_mk_ticks"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v67")))],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Call_1")))))
                                                                      [Ident («namespace».Short (implode (lit "v45"))),
                                                                        Ident («namespace».Short (implode (lit "v66"))),
                                                                        Ident («namespace».Short (implode (lit "v47"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "None"))))
                                                                          []]]],
                                                            Con none
                                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v46"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v46"))),
                                                                    Lit (IntLit (int_of_num 1))]]]))])])),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v63"))],
                                        Let (some (implode (lit "v62")))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvi_to_data_compile"))),
                                                              Ident («namespace».Short (implode (lit "v119")))],
                                                          Ident («namespace».Short (implode (lit "v120")))],
                                                      App (Test (Compare Lt) IntT)
                                                        [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                                  Ident («namespace».Short (implode (lit "v122")))],
                                              Ident («namespace».Short (implode (lit "v65")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v62"))))
                                            [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                                Mat (Ident («namespace».Short (implode (lit "v60"))))
                                                  [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                                      Let (some (implode (lit "v57")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "bvi_to_data_compile"))),
                                                                            App (Arith ast.Add IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v58"))),
                                                                                Lit (IntLit (int_of_num 1))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v58"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v120")))]],
                                                                    App (Test (Compare Lt) IntT)
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Lit (IntLit (int_of_num 0))]],
                                                                Ident («namespace».Short (implode (lit "v122")))],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v63"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]])
                                                        (Mat (Ident («namespace».Short (implode (lit "v57"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v56")),
                                                                  Pvar (implode (lit "v55"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v55"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v54")),
                                                                        Pvar (implode (lit "v53"))],
                                                                    Let (some (implode (lit "v52")))
                                                                      (Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "Some"))))
                                                                        [Con none
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v53"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []],
                                                                              App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "sptree_list_to_num_set"))),
                                                                                  App ListAppend
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v122"))),
                                                                                      Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v120")))]]]])
                                                                      (Let (some (implode (lit "v51")))
                                                                        (If
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v121"))))
                                                                          (Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Return_1")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v53"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]])
                                                                          (Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Skip_1")))))
                                                                            []))
                                                                        (Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Seq")))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v61"))),
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "datalang_mk_ticks"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v67")))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Seq")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Call_1")))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v52"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v66"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v59"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Some"))))
                                                                                              [Con none
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v58"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "explorerProg"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "Seq")))))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v56"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Long
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "explorerProg"))
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "Move")))))
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v53"))),
                                                                                                            App Opapp
                                                                                                              [Ident
                                                                                                                  («namespace».Long
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "List"))
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "hd")))),
                                                                                                                Ident
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "v54")))]]]]]],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v51")))]]],
                                                                            Con none
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v53"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []],
                                                                                App (Arith ast.Add IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v53"))),
                                                                                    Lit
                                                                                      (IntLit
                                                                                        (int_of_num
                                                                                          1))]]])))])]))])]))]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Force_2")))))
                                    [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                                  Let (some (implode (lit "v69")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "misc_any_el"))),
                                                Ident («namespace».Short (implode (lit "v70")))],
                                            Ident («namespace».Short (implode (lit "v120")))],
                                        Lit (IntLit (int_of_num 0))])
                                    (Let (some (implode (lit "v68")))
                                      (If (Ident («namespace».Short (implode (lit "v121"))))
                                        (Con (some («namespace».Short (implode (lit "None")))) [])
                                        (Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con none
                                              [Ident («namespace».Short (implode (lit "v119"))),
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_list_to_num_set"))),
                                                    App ListAppend
                                                      [Ident («namespace».Short (implode (lit "v122"))),
                                                        Ident («namespace».Short (implode (lit "v120")))]]]]))
                                      (Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Force")))))
                                            [Ident («namespace».Short (implode (lit "v68"))),
                                              Ident («namespace».Short (implode (lit "v71"))),
                                              Ident («namespace».Short (implode (lit "v69")))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v119"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "max"))),
                                                      App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v119"))),
                                                          Lit (IntLit (int_of_num 1))]],
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v69"))),
                                                      Lit (IntLit (int_of_num 1))]]]]))),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_1")))))
                                    [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                  Let (some (implode (lit "v77")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                        Ident («namespace».Short (implode (lit "v119")))],
                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v122")))],
                                        Ident («namespace».Short (implode (lit "v78")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v77"))))
                                      [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                          Mat (Ident («namespace».Short (implode (lit "v75"))))
                                            [(Pcon none [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                                Let (some (implode (lit "v72")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Seq")))))
                                                    [Ident («namespace».Short (implode (lit "v76"))),
                                                      App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "bvi_to_data_iassign"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v73")))],
                                                                      Ident («namespace».Short (implode (lit "v79")))],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "rev")))),
                                                                      Ident («namespace».Short (implode (lit "v74")))]],
                                                              Ident («namespace».Short (implode (lit "v122")))],
                                                          Ident («namespace».Short (implode (lit "v120")))]])
                                                  (Con none
                                                    [If (Ident («namespace».Short (implode (lit "v121"))))
                                                        (Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Seq")))))
                                                          [Ident («namespace».Short (implode (lit "v72"))),
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Return_1")))))
                                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v73"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]])
                                                        (Ident («namespace».Short (implode (lit "v72")))),
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v73"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          App (Arith ast.Add IntT)
                                                            [Ident («namespace».Short (implode (lit "v73"))),
                                                              Lit (IntLit (int_of_num 1))]]]))])])),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Letcall")))))
                                    [Pvar (implode (lit "v98")), Pvar (implode (lit "v97")), Pvar (implode (lit "v96")),
                                      Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                                  Let (some (implode (lit "v93")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                        Ident («namespace».Short (implode (lit "v119")))],
                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v122")))],
                                        Ident («namespace».Short (implode (lit "v95")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                      [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                          Mat (Ident («namespace».Short (implode (lit "v91"))))
                                            [(Pcon none [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                                                If
                                                  (App Equality
                                                    [Ident («namespace».Short (implode (lit "v94"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Return_2")))))
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "genlist")))),
                                                                  Fun (implode (lit "v80"))
                                                                    (Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Var_2")))))
                                                                      [Ident
                                                                          («namespace».Short (implode (lit "v80")))])],
                                                              Ident («namespace».Short (implode (lit "v98")))]]])
                                                  (Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Seq")))))
                                                        [Ident («namespace».Short (implode (lit "v92"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "datalang_mk_ticks"))),
                                                                  Ident («namespace».Short (implode (lit "v97")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Call_1")))))
                                                                [Con (some («namespace».Short (implode (lit "None"))))
                                                                    [],
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Ident («namespace».Short (implode (lit "v96")))],
                                                                  Ident («namespace».Short (implode (lit "v90"))),
                                                                  Con (some («namespace».Short (implode (lit "None"))))
                                                                    []]]],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v89"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          App (Arith ast.Add IntT)
                                                            [Ident («namespace».Short (implode (lit "v89"))),
                                                              Lit (IntLit (int_of_num 1))]]])
                                                  (Let (some (implode (lit "v87")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "genlist")))),
                                                            Fun (implode (lit "v88"))
                                                              (App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v89"))),
                                                                  Ident («namespace».Short (implode (lit "v88")))])],
                                                        Ident («namespace».Short (implode (lit "v98")))])
                                                    (Let (some (implode (lit "v86")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "bvi_to_data_compile"))),
                                                                          App (Arith ast.Add IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v89"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v98")))]],
                                                                      App ListAppend
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v87"))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v120")))]],
                                                                  Ident («namespace».Short (implode (lit "v121")))],
                                                              Ident («namespace».Short (implode (lit "v122")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v94"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                      (Mat (Ident («namespace».Short (implode (lit "v86"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v85")), Pvar (implode (lit "v84"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v84"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v83")),
                                                                      Pvar (implode (lit "v82"))],
                                                                  Let (some (implode (lit "v81")))
                                                                    (Con
                                                                      (some («namespace».Short (implode (lit "Some"))))
                                                                      [Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v87"))),
                                                                            App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "sptree_list_to_num_set"))),
                                                                                App ListAppend
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v122"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v120")))]]]])
                                                                    (Con none
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Seq")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Seq")))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v92"))),
                                                                                App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "datalang_mk_ticks"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v97")))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Call_1")))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v81"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "Some"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v96")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v90"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "None"))))
                                                                                          []]]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v85")))],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v83"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v82")))]]))])]))))])])),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Return_2")))))
                                    [Pvar (implode (lit "v104"))],
                                  Let (some (implode (lit "v103")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                        Ident («namespace».Short (implode (lit "v119")))],
                                                    Ident («namespace».Short (implode (lit "v120")))],
                                                App (Test (Compare Lt) IntT)
                                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                            Ident («namespace».Short (implode (lit "v122")))],
                                        Ident («namespace».Short (implode (lit "v104")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v103"))))
                                      [(Pcon none [Pvar (implode (lit "v102")), Pvar (implode (lit "v101"))],
                                          Mat (Ident («namespace».Short (implode (lit "v101"))))
                                            [(Pcon none [Pvar (implode (lit "v100")), Pvar (implode (lit "v99"))],
                                                Con none
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Seq")))))
                                                      [Ident («namespace».Short (implode (lit "v102"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Return_1")))))
                                                          [Ident («namespace».Short (implode (lit "v100")))]],
                                                    Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v99"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v99"))),
                                                            Lit (IntLit (int_of_num 1))]]])])]))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                            Let (some (implode (lit "v114")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                                  Ident («namespace».Short (implode (lit "v119")))],
                                              Ident («namespace».Short (implode (lit "v120")))],
                                          App (Test (Compare Lt) IntT)
                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                      Ident («namespace».Short (implode (lit "v122")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v118"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Mat (Ident («namespace».Short (implode (lit "v114"))))
                                [(Pcon none [Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                                    Mat (Ident («namespace».Short (implode (lit "v112"))))
                                      [(Pcon none [Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                                          Let (some (implode (lit "v109")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvi_to_data_compile"))),
                                                                Ident («namespace».Short (implode (lit "v110")))],
                                                            Ident («namespace».Short (implode (lit "v120")))],
                                                        App (Test (Compare Lt) IntT)
                                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "hd")))),
                                                            Ident («namespace».Short (implode (lit "v111")))],
                                                        Ident («namespace».Short (implode (lit "v122")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v116"))),
                                                    Ident («namespace».Short (implode (lit "v115")))]])
                                            (Mat (Ident («namespace».Short (implode (lit "v109"))))
                                              [(Pcon none [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v107"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v106")), Pvar (implode (lit "v105"))],
                                                        Con none
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Seq")))))
                                                              [Ident («namespace».Short (implode (lit "v113"))),
                                                                Ident («namespace».Short (implode (lit "v108")))],
                                                            Con none
                                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short (implode (lit "hd")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v111")))],
                                                                    Ident («namespace».Short (implode (lit "v106")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v105")))]])])]))])]))])])))))]
    (implode (lit "bvi_to_data_compile"))

/- HOL4: from_bviProg_env_7 = write «bvi_to_data_compile» bvi_to_data_compile_v from_bviProg_env_6 -/
def from_bviProg_env_7 : sem_env v :=
  write (implode (lit "bvi_to_data_compile")) bvi_to_data_compile_v from_bviProg_env_6

/- HOL4: data_space_pmakespace_v =
  Closure (merge_env from_bviProg_env_7 (merge_env from_dataProg_env_241 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],Var (Short «v1»));
        (Pcon (SOME (Short «Inr»)) [Pvar «v6»],
         Mat (Var (Short «v6»))
           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                 Con (SOME (Long «explorerProg» (Short «Seq»)))
                   [Con (SOME (Long «explorerProg» (Short «Makespace»))) [Var (Short «v5»); Var (Short «v3»)];
                    Var (Short «v2»)])])])]) -/
def data_space_pmakespace_v : v :=
  Closure (merge_env from_bviProg_env_7 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v6"))],
          Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Seq")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Makespace")))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v2")))])])])])

/- HOL4: from_bviProg_env_8 = write «data_space_pmakespace» data_space_pmakespace_v from_bviProg_env_7 -/
def from_bviProg_env_8 : sem_env v :=
  write (implode (lit "data_space_pmakespace")) data_space_pmakespace_v from_bviProg_env_7

/- HOL4: data_space_space_v =
  Recclosure (merge_env from_bviProg_env_8 (merge_env from_dataProg_env_241 init_env))
    [(«data_space_space»,«v76»,
      Mat (Var (Short «v76»))
        [(Pcon (SOME (Long «explorerProg» (Short «Skip_1»))) [],
          Con (SOME (Short «Inl»)) [Con (SOME (Long «explorerProg» (Short «Skip_1»))) []]);
         (Pcon (SOME (Long «explorerProg» (Short «Move»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Inl»))
            [Con (SOME (Long «explorerProg» (Short «Move»))) [Var (Short «v2»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_1»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Short «Inl»))
            [Con (SOME (Long «explorerProg» (Short «Call_1»)))
               [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Assign»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»],
          Con (SOME (Short «Inl»))
            [Con (SOME (Long «explorerProg» (Short «Assign»)))
               [Var (Short «v10»); Var (Short «v9»); Var (Short «v8»); Var (Short «v7»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Seq»))) [Pvar «v65»; Pvar «v64»],
          Let (SOME «v63»)
            (App Opapp
               [Var (Short «data_space_pmakespace»); App Opapp [Var (Short «data_space_space»); Var (Short «v65»)]])
            (Let (SOME «v62») (App Opapp [Var (Short «data_space_space»); Var (Short «v64»)])
               (Mat (Var (Short «v62»))
                  [(Pcon (SOME (Short «Inl»)) [Pvar «v33»],
                    Mat (Var (Short «v65»))
                      [(Pcon (SOME (Long «explorerProg» (Short «Skip_1»))) [],
                        Con (SOME (Short «Inl»)) [Var (Short «v33»)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Move»))) [Pvar «v12»; Pvar «v11»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Call_1»)))
                          [Pvar «v16»; Pvar «v15»; Pvar «v14»; Pvar «v13»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Assign»)))
                          [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Seq»))) [Pvar «v22»; Pvar «v21»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «If_1»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Makespace»))) [Pvar «v27»; Pvar «v26»],
                        Con (SOME (Short «Inr»))
                          [Con NONE [Var (Short «v27»); Con NONE [Var (Short «v26»); Var (Short «v33»)]]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Raise_1»))) [Pvar «v28»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Return_1»))) [Pvar «v29»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Tick_1»))) [],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]]);
                       (Pcon (SOME (Long «explorerProg» (Short «Force»))) [Pvar «v32»; Pvar «v31»; Pvar «v30»],
                        Con (SOME (Short «Inl»))
                          [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v63»); Var (Short «v33»)]])]);
                   (Pcon (SOME (Short «Inr»)) [Pvar «v61»],
                    Mat (Var (Short «v61»))
                      [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                        Mat (Var (Short «v59»))
                          [(Pcon NONE [Pvar «v58»; Pvar «v57»],
                            Mat (Var (Short «v65»))
                              [(Pcon (SOME (Long «explorerProg» (Short «Skip_1»))) [],
                                Con (SOME (Short «Inr»))
                                  [Con NONE [Var (Short «v60»); Con NONE [Var (Short «v58»); Var (Short «v57»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Move»))) [Pvar «v35»; Pvar «v34»],
                                Con (SOME (Short «Inr»))
                                  [Con NONE
                                     [Var (Short «v60»);
                                      Con NONE
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v34»)];
                                               Con NONE []];
                                            App Opapp
                                              [App Opapp [Var (Short «delete_1»); Var (Short «v35»)]; Var (Short «v58»)]];
                                         Con (SOME (Long «explorerProg» (Short «Seq»)))
                                           [Con (SOME (Long «explorerProg» (Short «Move»)))
                                              [Var (Short «v35»); Var (Short «v34»)]; Var (Short «v57»)]]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Call_1»)))
                                  [Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»],
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                     [Var (Short «v63»);
                                      App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Assign»)))
                                  [Pvar «v44»; Pvar «v43»; Pvar «v42»; Pvar «v41»],
                                Mat (Var (Short «v41»))
                                  [(Pcon (SOME (Short «None»)) [],
                                    Con (SOME (Short «Inr»))
                                      [Con NONE
                                         [App (Arith Add IntT)
                                            [App Opapp
                                               [App Opapp [Var (Short «data_space_op_space_req»); Var (Short «v43»)];
                                                App Opapp [Var (Long «List» (Short «length»)); Var (Short «v42»)]];
                                             Var (Short «v60»)];
                                          Con NONE
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Long «from_wordProg» (Short «sptree_list_insert»));
                                                   Var (Short «v42»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «delete_1»); Var (Short «v44»)];
                                                   Var (Short «v58»)]];
                                             Con (SOME (Long «explorerProg» (Short «Seq»)))
                                               [Con (SOME (Long «explorerProg» (Short «Assign»)))
                                                  [Var (Short «v44»); Var (Short «v43»); Var (Short «v42»);
                                                   Con (SOME (Short «None»)) []]; Var (Short «v57»)]]]]);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v40»],
                                    Con (SOME (Short «Inl»))
                                      [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                         [Var (Short «v63»);
                                          App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]])]);
                               (Pcon (SOME (Long «explorerProg» (Short «Seq»))) [Pvar «v46»; Pvar «v45»],
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                     [Var (Short «v63»);
                                      App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «If_1»))) [Pvar «v49»; Pvar «v48»; Pvar «v47»],
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                     [Var (Short «v63»);
                                      App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Makespace»))) [Pvar «v51»; Pvar «v50»],
                                Con (SOME (Short «Inr»))
                                  [Con NONE
                                     [Var (Short «v60»);
                                      Con NONE
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «from_wordProg» (Short «sptree_inter_2»)); Var (Short «v50»)];
                                            Var (Short «v58»)]; Var (Short «v57»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Raise_1»))) [Pvar «v52»],
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                     [Var (Short «v63»);
                                      App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Return_1»))) [Pvar «v53»],
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                     [Var (Short «v63»);
                                      App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Tick_1»))) [],
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                     [Var (Short «v63»);
                                      App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]]);
                               (Pcon (SOME (Long «explorerProg» (Short «Force»))) [Pvar «v56»; Pvar «v55»; Pvar «v54»],
                                Con (SOME (Short «Inl»))
                                  [Con (SOME (Long «explorerProg» (Short «Seq»)))
                                     [Var (Short «v63»);
                                      App Opapp [Var (Short «data_space_pmakespace»); Var (Short «v62»)]]])])])])])));
         (Pcon (SOME (Long «explorerProg» (Short «If_1»))) [Pvar «v68»; Pvar «v67»; Pvar «v66»],
          Con (SOME (Short «Inl»))
            [Con (SOME (Long «explorerProg» (Short «If_1»)))
               [Var (Short «v68»);
                App Opapp
                  [Var (Short «data_space_pmakespace»); App Opapp [Var (Short «data_space_space»); Var (Short «v67»)]];
                App Opapp
                  [Var (Short «data_space_pmakespace»); App Opapp [Var (Short «data_space_space»); Var (Short «v66»)]]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Makespace»))) [Pvar «v70»; Pvar «v69»],
          Con (SOME (Short «Inr»))
            [Con NONE
               [Var (Short «v70»); Con NONE [Var (Short «v69»); Con (SOME (Long «explorerProg» (Short «Skip_1»))) []]]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_1»))) [Pvar «v71»],
          Con (SOME (Short «Inl»)) [Con (SOME (Long «explorerProg» (Short «Raise_1»))) [Var (Short «v71»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Return_1»))) [Pvar «v72»],
          Con (SOME (Short «Inl»)) [Con (SOME (Long «explorerProg» (Short «Return_1»))) [Var (Short «v72»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_1»))) [],
          Con (SOME (Short «Inl»)) [Con (SOME (Long «explorerProg» (Short «Tick_1»))) []]);
         (Pcon (SOME (Long «explorerProg» (Short «Force»))) [Pvar «v75»; Pvar «v74»; Pvar «v73»],
          Con (SOME (Short «Inl»))
            [Con (SOME (Long «explorerProg» (Short «Force»))) [Var (Short «v75»); Var (Short «v74»); Var (Short «v73»)]])])]
    «data_space_space» -/
def data_space_space_v : v :=
  Recclosure (merge_env from_bviProg_env_8 (merge_env from_dataProg_env_241 init_env))
    [(implode (lit "data_space_space"), implode (lit "v76"),
        Mat (Ident («namespace».Short (implode (lit "v76"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Skip_1")))))
                [],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Skip_1")))))
                    []]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Move")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Move")))))
                    [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_1")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_1")))))
                    [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                      Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8")),
                  Pvar (implode (lit "v7"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                    [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                      Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Seq")))))
                [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
              Let (some (implode (lit "v63")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "data_space_space"))),
                        Ident («namespace».Short (implode (lit "v65")))]])
                (Let (some (implode (lit "v62")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "data_space_space"))),
                      Ident («namespace».Short (implode (lit "v64")))])
                  (Mat (Ident («namespace».Short (implode (lit "v62"))))
                    [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v33"))],
                        Mat (Ident («namespace».Short (implode (lit "v65"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Skip_1")))))
                                [],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Ident («namespace».Short (implode (lit "v33")))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Move")))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_1")))))
                                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14")),
                                  Pvar (implode (lit "v13"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                                  Pvar (implode (lit "v17"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Seq")))))
                                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_1")))))
                                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Makespace")))))
                                [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                              Con (some («namespace».Short (implode (lit "Inr"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v27"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Ident («namespace».Short (implode (lit "v33")))]]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_1")))))
                                [Pvar (implode (lit "v28"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Return_1")))))
                                [Pvar (implode (lit "v29"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_1")))))
                                [],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force")))))
                                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Seq")))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v33")))]])]),
                      (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v61"))],
                        Mat (Ident («namespace».Short (implode (lit "v61"))))
                          [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                              Mat (Ident («namespace».Short (implode (lit "v59"))))
                                [(Pcon none [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                                    Mat (Ident («namespace».Short (implode (lit "v65"))))
                                      [(Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Skip_1")))))
                                            [],
                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v60"))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v58"))),
                                                      Ident («namespace».Short (implode (lit "v57")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Move")))))
                                            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v60"))),
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "sptree_insert_1"))),
                                                                  Ident («namespace».Short (implode (lit "v34")))],
                                                              Con none []],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "delete_1"))),
                                                                  Ident («namespace».Short (implode (lit "v35")))],
                                                              Ident («namespace».Short (implode (lit "v58")))]],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Seq")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Move")))))
                                                            [Ident («namespace».Short (implode (lit "v35"))),
                                                              Ident («namespace».Short (implode (lit "v34")))],
                                                          Ident («namespace».Short (implode (lit "v57")))]]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Call_1")))))
                                            [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")),
                                              Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Ident («namespace».Short (implode (lit "v63"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                                                      Ident («namespace».Short (implode (lit "v62")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Assign")))))
                                            [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")),
                                              Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                          Mat (Ident («namespace».Short (implode (lit "v41"))))
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "Inr"))))
                                                  [Con none
                                                      [App (Arith ast.Add IntT)
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "data_space_op_space_req"))),
                                                                    Ident («namespace».Short (implode (lit "v43")))],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "length")))),
                                                                    Ident («namespace».Short (implode (lit "v42")))]],
                                                            Ident («namespace».Short (implode (lit "v60")))],
                                                        Con none
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "from_wordProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_list_insert")))),
                                                                    Ident («namespace».Short (implode (lit "v42")))],
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "delete_1"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v44")))],
                                                                    Ident («namespace».Short (implode (lit "v58")))]],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Seq")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Assign")))))
                                                                  [Ident («namespace».Short (implode (lit "v44"))),
                                                                    Ident («namespace».Short (implode (lit "v43"))),
                                                                    Ident («namespace».Short (implode (lit "v42"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []],
                                                                Ident («namespace».Short (implode (lit "v57")))]]]]),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v40"))],
                                                Con (some («namespace».Short (implode (lit "Inl"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Seq")))))
                                                      [Ident («namespace».Short (implode (lit "v63"))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "data_space_pmakespace"))),
                                                            Ident («namespace».Short (implode (lit "v62")))]]])]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Seq")))))
                                            [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Ident («namespace».Short (implode (lit "v63"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                                                      Ident («namespace».Short (implode (lit "v62")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "If_1")))))
                                            [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")),
                                              Pvar (implode (lit "v47"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Ident («namespace».Short (implode (lit "v63"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                                                      Ident («namespace».Short (implode (lit "v62")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Makespace")))))
                                            [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                          Con (some («namespace».Short (implode (lit "Inr"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v60"))),
                                                  Con none
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short (implode (lit "sptree_inter_2")))),
                                                              Ident («namespace».Short (implode (lit "v50")))],
                                                          Ident («namespace».Short (implode (lit "v58")))],
                                                      Ident («namespace».Short (implode (lit "v57")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Raise_1")))))
                                            [Pvar (implode (lit "v52"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Ident («namespace».Short (implode (lit "v63"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                                                      Ident («namespace».Short (implode (lit "v62")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Return_1")))))
                                            [Pvar (implode (lit "v53"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Ident («namespace».Short (implode (lit "v63"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                                                      Ident («namespace».Short (implode (lit "v62")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Tick_1")))))
                                            [],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Ident («namespace».Short (implode (lit "v63"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                                                      Ident («namespace».Short (implode (lit "v62")))]]]),
                                        (Pcon
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Force")))))
                                            [Pvar (implode (lit "v56")), Pvar (implode (lit "v55")),
                                              Pvar (implode (lit "v54"))],
                                          Con (some («namespace».Short (implode (lit "Inl"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Seq")))))
                                                [Ident («namespace».Short (implode (lit "v63"))),
                                                  App Opapp
                                                    [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                                                      Ident («namespace».Short (implode (lit "v62")))]]])])])])]))),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_1")))))
                [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_1")))))
                    [Ident («namespace».Short (implode (lit "v68"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "data_space_space"))),
                              Ident («namespace».Short (implode (lit "v67")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "data_space_space"))),
                              Ident («namespace».Short (implode (lit "v66")))]]]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Makespace")))))
                [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [Con none
                    [Ident («namespace».Short (implode (lit "v70"))),
                      Con none
                        [Ident («namespace».Short (implode (lit "v69"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Skip_1")))))
                            []]]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_1")))))
                [Pvar (implode (lit "v71"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_1")))))
                    [Ident («namespace».Short (implode (lit "v71")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_1")))))
                [Pvar (implode (lit "v72"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_1")))))
                    [Ident («namespace».Short (implode (lit "v72")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_1")))))
                [],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_1")))))
                    []]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force")))))
                [Pvar (implode (lit "v75")), Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force")))))
                    [Ident («namespace».Short (implode (lit "v75"))), Ident («namespace».Short (implode (lit "v74"))),
                      Ident («namespace».Short (implode (lit "v73")))]])])]
    (implode (lit "data_space_space"))

/- HOL4: from_bviProg_env_9 = write «data_space_space» data_space_space_v from_bviProg_env_8 -/
def from_bviProg_env_9 : sem_env v :=
  write (implode (lit "data_space_space")) data_space_space_v from_bviProg_env_8

/- HOL4: data_space_compile_v =
  Closure (merge_env from_bviProg_env_9 (merge_env from_dataProg_env_241 init_env)) «v1»
    (App Opapp [Var (Short «data_space_pmakespace»); App Opapp [Var (Short «data_space_space»); Var (Short «v1»)]]) -/
def data_space_compile_v : v :=
  Closure (merge_env from_bviProg_env_9 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "data_space_pmakespace"))),
        App Opapp
          [Ident («namespace».Short (implode (lit "data_space_space"))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_bviProg_env_10 = write «data_space_compile» data_space_compile_v from_bviProg_env_9 -/
def from_bviProg_env_10 : sem_env v :=
  write (implode (lit "data_space_compile")) data_space_compile_v from_bviProg_env_9

/- HOL4: data_simp_pseq_v =
  Closure (merge_env from_bviProg_env_10 (merge_env from_dataProg_env_241 init_env)) «v1»
    (Fun «v2»
       (If (App Equality [Var (Short «v2»); Con (SOME (Long «explorerProg» (Short «Skip_1»))) []]) (Var (Short «v1»))
          (Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v1»); Var (Short «v2»)]))) -/
def data_simp_pseq_v : v :=
  Closure (merge_env from_bviProg_env_10 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If
        (App Equality
          [Ident («namespace».Short (implode (lit "v2"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Skip_1")))))
              []])
        (Ident («namespace».Short (implode (lit "v1"))))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Seq")))))
          [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_bviProg_env_11 = write «data_simp_pseq» data_simp_pseq_v from_bviProg_env_10 -/
def from_bviProg_env_11 : sem_env v :=
  write (implode (lit "data_simp_pseq")) data_simp_pseq_v from_bviProg_env_10

/- HOL4: data_simp_simp_v =
  Recclosure (merge_env from_bviProg_env_11 (merge_env from_dataProg_env_241 init_env))
    [(«data_simp_simp»,«v26»,
      Fun «v27»
        (Mat (Var (Short «v26»))
           [(Pcon (SOME (Long «explorerProg» (Short «Skip_1»))) [],Var (Short «v27»));
            (Pcon (SOME (Long «explorerProg» (Short «Move»))) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «data_simp_pseq»);
                   Con (SOME (Long «explorerProg» (Short «Move»))) [Var (Short «v2»); Var (Short «v1»)]];
                Var (Short «v27»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Call_1»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
             Mat (Var (Short «v6»))
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp
                   [App Opapp
                      [Var (Short «data_simp_pseq»);
                       Con (SOME (Long «explorerProg» (Short «Call_1»)))
                         [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»); Con (SOME (Short «None»)) []]];
                    Var (Short «v27»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                 Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     App Opapp
                       [App Opapp
                          [Var (Short «data_simp_pseq»);
                           Con (SOME (Long «explorerProg» (Short «Call_1»)))
                             [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»);
                              Con (SOME (Short «Some»))
                                [Con NONE
                                   [Var (Short «v4»);
                                    App Opapp
                                      [App Opapp [Var (Short «data_simp_simp»); Var (Short «v3»)];
                                       Con (SOME (Long «explorerProg» (Short «Skip_1»))) []]]]]]; Var (Short «v27»)])])]);
            (Pcon (SOME (Long «explorerProg» (Short «Assign»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»],
             App Opapp
               [App Opapp
                  [Var (Short «data_simp_pseq»);
                   Con (SOME (Long «explorerProg» (Short «Assign»)))
                     [Var (Short «v13»); Var (Short «v12»); Var (Short «v11»); Var (Short «v10»)]]; Var (Short «v27»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Seq»))) [Pvar «v15»; Pvar «v14»],
             App Opapp
               [App Opapp [Var (Short «data_simp_simp»); Var (Short «v15»)];
                App Opapp [App Opapp [Var (Short «data_simp_simp»); Var (Short «v14»)]; Var (Short «v27»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «If_1»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
             App Opapp
               [App Opapp
                  [Var (Short «data_simp_pseq»);
                   Con (SOME (Long «explorerProg» (Short «If_1»)))
                     [Var (Short «v18»);
                      App Opapp
                        [App Opapp [Var (Short «data_simp_simp»); Var (Short «v17»)];
                         Con (SOME (Long «explorerProg» (Short «Skip_1»))) []];
                      App Opapp
                        [App Opapp [Var (Short «data_simp_simp»); Var (Short «v16»)];
                         Con (SOME (Long «explorerProg» (Short «Skip_1»))) []]]]; Var (Short «v27»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Makespace»))) [Pvar «v20»; Pvar «v19»],
             App Opapp
               [App Opapp
                  [Var (Short «data_simp_pseq»);
                   Con (SOME (Long «explorerProg» (Short «Makespace»))) [Var (Short «v20»); Var (Short «v19»)]];
                Var (Short «v27»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Raise_1»))) [Pvar «v21»],
             Con (SOME (Long «explorerProg» (Short «Raise_1»))) [Var (Short «v21»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Return_1»))) [Pvar «v22»],
             Con (SOME (Long «explorerProg» (Short «Return_1»))) [Var (Short «v22»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_1»))) [],
             App Opapp
               [App Opapp [Var (Short «data_simp_pseq»); Con (SOME (Long «explorerProg» (Short «Tick_1»))) []];
                Var (Short «v27»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Force»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
             App Opapp
               [App Opapp
                  [Var (Short «data_simp_pseq»);
                   Con (SOME (Long «explorerProg» (Short «Force»)))
                     [Var (Short «v25»); Var (Short «v24»); Var (Short «v23»)]]; Var (Short «v27»)])]))]
    «data_simp_simp» -/
def data_simp_simp_v : v :=
  Recclosure (merge_env from_bviProg_env_11 (merge_env from_dataProg_env_241 init_env))
    [(implode (lit "data_simp_simp"), implode (lit "v26"),
        Fun (implode (lit "v27"))
          (Mat (Ident («namespace».Short (implode (lit "v26"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Skip_1")))))
                  [],
                Ident («namespace».Short (implode (lit "v27")))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Move")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Move")))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]],
                    Ident («namespace».Short (implode (lit "v27")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_1")))))
                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                    Pvar (implode (lit "v6"))],
                Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_1")))))
                                [Ident («namespace».Short (implode (lit "v9"))),
                                  Ident («namespace».Short (implode (lit "v8"))),
                                  Ident («namespace».Short (implode (lit "v7"))),
                                  Con (some («namespace».Short (implode (lit "None")))) []]],
                          Ident («namespace».Short (implode (lit "v27")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                      Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Call_1")))))
                                      [Ident («namespace».Short (implode (lit "v9"))),
                                        Ident («namespace».Short (implode (lit "v8"))),
                                        Ident («namespace».Short (implode (lit "v7"))),
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con none
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "data_simp_simp"))),
                                                        Ident («namespace».Short (implode (lit "v3")))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Skip_1")))))
                                                      []]]]]],
                                Ident («namespace».Short (implode (lit "v27")))])])]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11")),
                    Pvar (implode (lit "v10"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Assign")))))
                          [Ident («namespace».Short (implode (lit "v13"))),
                            Ident («namespace».Short (implode (lit "v12"))),
                            Ident («namespace».Short (implode (lit "v11"))),
                            Ident («namespace».Short (implode (lit "v10")))]],
                    Ident («namespace».Short (implode (lit "v27")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Seq")))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_simp_simp"))),
                        Ident («namespace».Short (implode (lit "v15")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_simp_simp"))),
                            Ident («namespace».Short (implode (lit "v14")))],
                        Ident («namespace».Short (implode (lit "v27")))]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_1")))))
                  [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_1")))))
                          [Ident («namespace».Short (implode (lit "v18"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_simp_simp"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Skip_1")))))
                                  []],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "data_simp_simp"))),
                                    Ident («namespace».Short (implode (lit "v16")))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Skip_1")))))
                                  []]]],
                    Ident («namespace».Short (implode (lit "v27")))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Makespace")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Makespace")))))
                          [Ident («namespace».Short (implode (lit "v20"))),
                            Ident («namespace».Short (implode (lit "v19")))]],
                    Ident («namespace».Short (implode (lit "v27")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_1")))))
                  [Pvar (implode (lit "v21"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_1")))))
                  [Ident («namespace».Short (implode (lit "v21")))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_1")))))
                  [Pvar (implode (lit "v22"))],
                Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_1")))))
                  [Ident («namespace».Short (implode (lit "v22")))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_1")))))
                  [],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Tick_1")))))
                          []],
                    Ident («namespace».Short (implode (lit "v27")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force")))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "data_simp_pseq"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Force")))))
                          [Ident («namespace».Short (implode (lit "v25"))),
                            Ident («namespace».Short (implode (lit "v24"))),
                            Ident («namespace».Short (implode (lit "v23")))]],
                    Ident («namespace».Short (implode (lit "v27")))])]))]
    (implode (lit "data_simp_simp"))

/- HOL4: from_bviProg_env_12 = write «data_simp_simp» data_simp_simp_v from_bviProg_env_11 -/
def from_bviProg_env_12 : sem_env v :=
  write (implode (lit "data_simp_simp")) data_simp_simp_v from_bviProg_env_11

/- HOL4: backend_common_list_delete_v =
  Recclosure (merge_env from_bviProg_env_12 (merge_env from_dataProg_env_241 init_env))
    [(«backend_common_list_delete»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «backend_common_list_delete»); Var (Short «v1»)];
                App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v2»)]; Var (Short «v4»)]])]))]
    «backend_common_list_delete» -/
def backend_common_list_delete_v : v :=
  Recclosure (merge_env from_bviProg_env_12 (merge_env from_dataProg_env_241 init_env))
    [(implode (lit "backend_common_list_delete"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "backend_common_list_delete"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "delete_1"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "backend_common_list_delete"))

/- HOL4: from_bviProg_env_13 = write «backend_common_list_delete» backend_common_list_delete_v from_bviProg_env_12 -/
def from_bviProg_env_13 : sem_env v :=
  write (implode (lit "backend_common_list_delete")) backend_common_list_delete_v from_bviProg_env_12

/- HOL4: data_live_is_pure_v =
  Closure (merge_env from_bviProg_env_13 (merge_env from_dataProg_env_241 init_env)) «v145»
    (Mat (Var (Short «v145»))
       [(Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v3»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Globop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Setglobal»))) [Pvar «v6»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Globop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Setglobalsptr»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Wordopw»))) [Pcon (SOME (Long «Ast» (Short «W64»))) []; Pvar «v12»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Wordshift»)))
              [Pcon (SOME (Long «Ast» (Short «W64»))) []; Pvar «v20»; Pvar «v19»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Wordshiftvar»)))
              [Pcon (SOME (Long «Ast» (Short «W64»))) []; Pvar «v24»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pcon (SOME (Long «explorerProg» (Short «Wordfromint»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pcon (SOME (Long «explorerProg» (Short «Wordtoint»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Wordfromword»))) [Pvar «v33»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Fp_uop»))) [Pvar «v36»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Fp_bop»))) [Pvar «v39»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Fp_top»))) [Pvar «v42»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Build»))) [Pvar «v45»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v48»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v51»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v54»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pcon (SOME (Long «explorerProg» (Short «Listappend»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pcon (SOME (Long «explorerProg» (Short «Equal_2»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Polycompare»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pcon (SOME (Long «explorerProg» (Short «Ptrequal»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Ref»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Refbyte»))) [Pvar «v72»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Refarray»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Update»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Mutcons»))) [Pvar «v86»; Pvar «v85»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Updatecons»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Finalisecons»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Updatebyte»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Updatebit»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Fromlistbyte»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Copyword»))) [Pvar «v105»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Copybyte»))) [Pvar «v108»]],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Xorbyte»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Add_2»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Sub_2»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mult»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Div_2»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Mod»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Less_2»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pcon (SOME (Long «explorerProg» (Short «Lesseq»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pcon (SOME (Long «explorerProg» (Short «Configgc»))) []],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Thunkop»))) [Pvar «v141»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v144»,App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def data_live_is_pure_v : v :=
  Closure (merge_env from_bviProg_env_13 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v145"))
    (Mat (Ident («namespace».Short (implode (lit "v145"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobal")))))
                [Pvar (implode (lit "v6"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobalsptr")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordopw")))))
                [Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64"))))) [],
                  Pvar (implode (lit "v12"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordshift")))))
                [Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64"))))) [],
                  Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordshiftvar")))))
                [Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64"))))) [],
                  Pvar (implode (lit "v24"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordfromint")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordtoint")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordfromword")))))
                [Pvar (implode (lit "v33"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_uop")))))
                [Pvar (implode (lit "v36"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_bop")))))
                [Pvar (implode (lit "v39"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fp_top")))))
                [Pvar (implode (lit "v42"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                [Pvar (implode (lit "v45"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                [Pvar (implode (lit "v48"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Consextend")))))
                [Pvar (implode (lit "v51"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                [Pvar (implode (lit "v54"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Polycompare")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ptrequal")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ref")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refbyte")))))
                [Pvar (implode (lit "v72"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refarray")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Update")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mutcons")))))
                [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatecons")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Finalisecons")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebyte")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebit")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlistbyte")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copyword")))))
                [Pvar (implode (lit "v105"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copybyte")))))
                [Pvar (implode (lit "v108"))]],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xorbyte")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lesseq")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install"))))) [],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Configgc")))))
                []],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v141"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pvar (implode (lit "v144")),
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_bviProg_env_14 = write «data_live_is_pure» data_live_is_pure_v from_bviProg_env_13 -/
def from_bviProg_env_14 : sem_env v :=
  write (implode (lit "data_live_is_pure")) data_live_is_pure_v from_bviProg_env_13

/- HOL4: data_live_compile_v =
  Recclosure (merge_env from_bviProg_env_14 (merge_env from_dataProg_env_241 init_env))
    [(«data_live_compile»,«v58»,
      Fun «v59»
        (Mat (Var (Short «v58»))
           [(Pcon (SOME (Long «explorerProg» (Short «Skip_1»))) [],
             Con NONE [Con (SOME (Long «explorerProg» (Short «Skip_1»))) []; Var (Short «v59»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Move»))) [Pvar «v2»; Pvar «v1»],
             Con NONE
               [Con (SOME (Long «explorerProg» (Short «Move»))) [Var (Short «v2»); Var (Short «v1»)];
                App Opapp
                  [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v1»)]; Con NONE []];
                   App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v2»)]; Var (Short «v59»)]]]);
            (Pcon (SOME (Long «explorerProg» (Short «Call_1»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
             Mat (Var (Short «v20»))
               [(Pcon (SOME (Short «None»)) [],
                 Con NONE
                   [Con (SOME (Long «explorerProg» (Short «Call_1»)))
                      [Con (SOME (Short «None»)) []; Var (Short «v19»); Var (Short «v18»); Var (Short «v17»)];
                    App Opapp [Var (Short «sptree_list_to_num_set»); Var (Short «v18»)]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v16»],
                 Mat (Var (Short «v16»))
                   [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                     Mat (Var (Short «v17»))
                       [(Pcon (SOME (Short «None»)) [],
                         Let (SOME «v4»)
                           (App Opapp
                              [App Opapp [Var (Long «from_wordProg» (Short «sptree_inter_2»)); Var (Short «v14»)];
                               App Opapp
                                 [App Opapp [Var (Short «backend_common_list_delete»); Var (Short «v15»)];
                                  Var (Short «v59»)]])
                           (Let (SOME «v3»)
                              (App Opapp
                                 [App Opapp [Var (Long «from_wordProg» (Short «sptree_list_insert»)); Var (Short «v18»)];
                                  Var (Short «v4»)])
                              (Con NONE
                                 [Con (SOME (Long «explorerProg» (Short «Call_1»)))
                                    [Con (SOME (Short «Some»)) [Con NONE [Var (Short «v15»); Var (Short «v4»)]];
                                     Var (Short «v19»); Var (Short «v18»); Con (SOME (Short «None»)) []];
                                  Var (Short «v3»)])));
                        (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                         Mat (Var (Short «v13»))
                           [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                             Let (SOME «v10»)
                               (App Opapp
                                  [App Opapp [Var (Short «data_live_compile»); Var (Short «v11»)]; Var (Short «v59»)])
                               (Mat (Var (Short «v10»))
                                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                    Let (SOME «v7»)
                                      (App Opapp
                                         [App Opapp
                                            [Var (Short «union_1»);
                                             App Opapp
                                               [App Opapp [Var (Short «backend_common_list_delete»); Var (Short «v15»)];
                                                Var (Short «v59»)]];
                                          App Opapp
                                            [App Opapp [Var (Short «delete_1»); Var (Short «v12»)]; Var (Short «v8»)]])
                                      (Let (SOME «v6»)
                                         (App Opapp
                                            [App Opapp
                                               [Var (Long «from_wordProg» (Short «sptree_inter_2»)); Var (Short «v14»)];
                                             Var (Short «v7»)])
                                         (Let (SOME «v5»)
                                            (App Opapp
                                               [App Opapp
                                                  [Var (Long «from_wordProg» (Short «sptree_list_insert»));
                                                   Var (Short «v18»)]; Var (Short «v6»)])
                                            (Con NONE
                                               [Con (SOME (Long «explorerProg» (Short «Call_1»)))
                                                  [Con (SOME (Short «Some»))
                                                     [Con NONE [Var (Short «v15»); Var (Short «v6»)]];
                                                   Var (Short «v19»); Var (Short «v18»);
                                                   Con (SOME (Short «Some»))
                                                     [Con NONE [Var (Short «v12»); Var (Short «v9»)]]];
                                                Var (Short «v5»)]))))]))])])])]);
            (Pcon (SOME (Long «explorerProg» (Short «Assign»))) [Pvar «v27»; Pvar «v26»; Pvar «v25»; Pvar «v24»],
             Mat (Var (Short «v24»))
               [(Pcon (SOME (Short «None»)) [],
                 If
                   (Log Andalso
                      (App Opapp
                         [Var (Short «option_is_none»);
                          App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v27»)]; Var (Short «v59»)]])
                      (App Opapp [Var (Short «data_live_is_pure»); Var (Short «v26»)]))
                   (Con NONE [Con (SOME (Long «explorerProg» (Short «Skip_1»))) []; Var (Short «v59»)])
                   (Let (SOME «v21»)
                      (App Opapp
                         [App Opapp [Var (Long «from_wordProg» (Short «sptree_list_insert»)); Var (Short «v25»)];
                          App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v27»)]; Var (Short «v59»)]])
                      (Con NONE
                         [Con (SOME (Long «explorerProg» (Short «Assign»)))
                            [Var (Short «v27»); Var (Short «v26»); Var (Short «v25»); Con (SOME (Short «None»)) []];
                          Var (Short «v21»)])));
                (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                 Let (SOME «v22»)
                   (App Opapp
                      [App Opapp [Var (Long «from_wordProg» (Short «sptree_inter_2»)); Var (Short «v23»)];
                       App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v27»)]; Var (Short «v59»)]])
                   (Con NONE
                      [Con (SOME (Long «explorerProg» (Short «Assign»)))
                         [Var (Short «v27»); Var (Short «v26»); Var (Short «v25»);
                          Con (SOME (Short «Some»)) [Var (Short «v22»)]];
                       App Opapp
                         [App Opapp [Var (Long «from_wordProg» (Short «sptree_list_insert»)); Var (Short «v25»)];
                          Var (Short «v22»)]]))]);
            (Pcon (SOME (Long «explorerProg» (Short «Seq»))) [Pvar «v35»; Pvar «v34»],
             Let (SOME «v33»)
               (App Opapp [App Opapp [Var (Short «data_live_compile»); Var (Short «v34»)]; Var (Short «v59»)])
               (Mat (Var (Short «v33»))
                  [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                    Let (SOME «v30»)
                      (App Opapp [App Opapp [Var (Short «data_live_compile»); Var (Short «v35»)]; Var (Short «v31»)])
                      (Mat (Var (Short «v30»))
                         [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                           Con NONE
                             [Con (SOME (Long «explorerProg» (Short «Seq»))) [Var (Short «v29»); Var (Short «v32»)];
                              Var (Short «v28»)])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «If_1»))) [Pvar «v44»; Pvar «v43»; Pvar «v42»],
             Let (SOME «v41»)
               (App Opapp [App Opapp [Var (Short «data_live_compile»); Var (Short «v42»)]; Var (Short «v59»)])
               (Mat (Var (Short «v41»))
                  [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                    Let (SOME «v38»)
                      (App Opapp [App Opapp [Var (Short «data_live_compile»); Var (Short «v43»)]; Var (Short «v59»)])
                      (Mat (Var (Short «v38»))
                         [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                           Con NONE
                             [Con (SOME (Long «explorerProg» (Short «If_1»)))
                                [Var (Short «v44»); Var (Short «v37»); Var (Short «v40»)];
                              App Opapp
                                [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v44»)]; Con NONE []];
                                 App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v36»)]; Var (Short «v39»)]]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Makespace»))) [Pvar «v47»; Pvar «v46»],
             Let (SOME «v45»)
               (App Opapp
                  [App Opapp [Var (Long «from_wordProg» (Short «sptree_inter_2»)); Var (Short «v46»)];
                   Var (Short «v59»)])
               (Con NONE
                  [Con (SOME (Long «explorerProg» (Short «Makespace»))) [Var (Short «v47»); Var (Short «v45»)];
                   Var (Short «v45»)]));
            (Pcon (SOME (Long «explorerProg» (Short «Raise_1»))) [Pvar «v48»],
             Con NONE
               [Con (SOME (Long «explorerProg» (Short «Raise_1»))) [Var (Short «v48»)];
                App Opapp
                  [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v48»)]; Con NONE []];
                   Con (SOME (Short «Ln»)) []]]);
            (Pcon (SOME (Long «explorerProg» (Short «Return_1»))) [Pvar «v49»],
             Con NONE
               [Con (SOME (Long «explorerProg» (Short «Return_1»))) [Var (Short «v49»)];
                App Opapp
                  [App Opapp [Var (Long «from_wordProg» (Short «sptree_list_insert»)); Var (Short «v49»)];
                   Con (SOME (Short «Ln»)) []]]);
            (Pcon (SOME (Long «explorerProg» (Short «Tick_1»))) [],
             Con NONE [Con (SOME (Long «explorerProg» (Short «Tick_1»))) []; Var (Short «v59»)]);
            (Pcon (SOME (Long «explorerProg» (Short «Force»))) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
             Mat (Var (Short «v57»))
               [(Pcon (SOME (Short «None»)) [],
                 Con NONE
                   [Con (SOME (Long «explorerProg» (Short «Force»)))
                      [Con (SOME (Short «None»)) []; Var (Short «v56»); Var (Short «v55»)];
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v55»)]; Con NONE []];
                       Con (SOME (Short «Ln»)) []]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v54»],
                 Mat (Var (Short «v54»))
                   [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                     Let (SOME «v51»)
                       (App Opapp
                          [App Opapp [Var (Long «from_wordProg» (Short «sptree_inter_2»)); Var (Short «v52»)];
                           App Opapp [App Opapp [Var (Short «delete_1»); Var (Short «v53»)]; Var (Short «v59»)]])
                       (Let (SOME «v50»)
                          (App Opapp
                             [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v55»)]; Con NONE []];
                              Var (Short «v51»)])
                          (Con NONE
                             [Con (SOME (Long «explorerProg» (Short «Force»)))
                                [Con (SOME (Short «Some»)) [Con NONE [Var (Short «v53»); Var (Short «v51»)]];
                                 Var (Short «v56»); Var (Short «v55»)]; Var (Short «v50»)])))])])]))]
    «data_live_compile» -/
def data_live_compile_v : v :=
  Recclosure (merge_env from_bviProg_env_14 (merge_env from_dataProg_env_241 init_env))
    [(implode (lit "data_live_compile"), implode (lit "v58"),
        Fun (implode (lit "v59"))
          (Mat (Ident («namespace».Short (implode (lit "v58"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Skip_1")))))
                  [],
                Con none
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Skip_1")))))
                      [],
                    Ident («namespace».Short (implode (lit "v59")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Move")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Move")))))
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con none []],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v59")))]]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_1")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                    Pvar (implode (lit "v17"))],
                Mat (Ident («namespace».Short (implode (lit "v20"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_1")))))
                            [Con (some («namespace».Short (implode (lit "None")))) [],
                              Ident («namespace».Short (implode (lit "v19"))),
                              Ident («namespace».Short (implode (lit "v18"))),
                              Ident («namespace».Short (implode (lit "v17")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_list_to_num_set"))),
                              Ident («namespace».Short (implode (lit "v18")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v16"))],
                      Mat (Ident («namespace».Short (implode (lit "v16"))))
                        [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                            Mat (Ident («namespace».Short (implode (lit "v17"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Let (some (implode (lit "v4")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_wordProg"))
                                                («namespace».Short (implode (lit "sptree_inter_2")))),
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "backend_common_list_delete"))),
                                                Ident («namespace».Short (implode (lit "v15")))],
                                            Ident («namespace».Short (implode (lit "v59")))]])
                                    (Let (some (implode (lit "v3")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_wordProg"))
                                                  («namespace».Short (implode (lit "sptree_list_insert")))),
                                              Ident («namespace».Short (implode (lit "v18")))],
                                          Ident («namespace».Short (implode (lit "v4")))])
                                      (Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Call_1")))))
                                            [Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con none
                                                    [Ident («namespace».Short (implode (lit "v15"))),
                                                      Ident («namespace».Short (implode (lit "v4")))]],
                                              Ident («namespace».Short (implode (lit "v19"))),
                                              Ident («namespace».Short (implode (lit "v18"))),
                                              Con (some («namespace».Short (implode (lit "None")))) []],
                                          Ident («namespace».Short (implode (lit "v3")))]))),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v13"))],
                                  Mat (Ident («namespace».Short (implode (lit "v13"))))
                                    [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                        Let (some (implode (lit "v10")))
                                          (App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "data_live_compile"))),
                                                  Ident («namespace».Short (implode (lit "v11")))],
                                              Ident («namespace».Short (implode (lit "v59")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                            [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                                Let (some (implode (lit "v7")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "union_1"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "backend_common_list_delete"))),
                                                                  Ident («namespace».Short (implode (lit "v15")))],
                                                              Ident («namespace».Short (implode (lit "v59")))]],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "delete_1"))),
                                                              Ident («namespace».Short (implode (lit "v12")))],
                                                          Ident («namespace».Short (implode (lit "v8")))]])
                                                  (Let (some (implode (lit "v6")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "from_wordProg"))
                                                                («namespace».Short (implode (lit "sptree_inter_2")))),
                                                            Ident («namespace».Short (implode (lit "v14")))],
                                                        Ident («namespace».Short (implode (lit "v7")))])
                                                    (Let (some (implode (lit "v5")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_wordProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "sptree_list_insert")))),
                                                              Ident («namespace».Short (implode (lit "v18")))],
                                                          Ident («namespace».Short (implode (lit "v6")))])
                                                      (Con none
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Call_1")))))
                                                            [Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con none
                                                                    [Ident («namespace».Short (implode (lit "v15"))),
                                                                      Ident («namespace».Short (implode (lit "v6")))]],
                                                              Ident («namespace».Short (implode (lit "v19"))),
                                                              Ident («namespace».Short (implode (lit "v18"))),
                                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Con none
                                                                    [Ident («namespace».Short (implode (lit "v12"))),
                                                                      Ident («namespace».Short (implode (lit "v9")))]]],
                                                          Ident
                                                            («namespace».Short (implode (lit "v5")))]))))]))])])])]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Assign")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26")), Pvar (implode (lit "v25")),
                    Pvar (implode (lit "v24"))],
                Mat (Ident («namespace».Short (implode (lit "v24"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      If
                        (Log Andalso
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "option_is_none"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  Ident («namespace».Short (implode (lit "v59")))]])
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "data_live_is_pure"))),
                              Ident («namespace».Short (implode (lit "v26")))]))
                        (Con none
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Skip_1")))))
                              [],
                            Ident («namespace».Short (implode (lit "v59")))])
                        (Let (some (implode (lit "v21")))
                          (App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_wordProg"))
                                      («namespace».Short (implode (lit "sptree_list_insert")))),
                                  Ident («namespace».Short (implode (lit "v25")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "delete_1"))),
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  Ident («namespace».Short (implode (lit "v59")))]])
                          (Con none
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Assign")))))
                                [Ident («namespace».Short (implode (lit "v27"))),
                                  Ident («namespace».Short (implode (lit "v26"))),
                                  Ident («namespace».Short (implode (lit "v25"))),
                                  Con (some («namespace».Short (implode (lit "None")))) []],
                              Ident («namespace».Short (implode (lit "v21")))]))),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                      Let (some (implode (lit "v22")))
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_wordProg"))
                                    («namespace».Short (implode (lit "sptree_inter_2")))),
                                Ident («namespace».Short (implode (lit "v23")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "delete_1"))),
                                    Ident («namespace».Short (implode (lit "v27")))],
                                Ident («namespace».Short (implode (lit "v59")))]])
                        (Con none
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Assign")))))
                              [Ident («namespace».Short (implode (lit "v27"))),
                                Ident («namespace».Short (implode (lit "v26"))),
                                Ident («namespace».Short (implode (lit "v25"))),
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v22")))]],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_wordProg"))
                                        («namespace».Short (implode (lit "sptree_list_insert")))),
                                    Ident («namespace».Short (implode (lit "v25")))],
                                Ident («namespace».Short (implode (lit "v22")))]]))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Seq")))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                Let (some (implode (lit "v33")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_live_compile"))),
                          Ident («namespace».Short (implode (lit "v34")))],
                      Ident («namespace».Short (implode (lit "v59")))])
                  (Mat (Ident («namespace».Short (implode (lit "v33"))))
                    [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                        Let (some (implode (lit "v30")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_live_compile"))),
                                  Ident («namespace».Short (implode (lit "v35")))],
                              Ident («namespace».Short (implode (lit "v31")))])
                          (Mat (Ident («namespace».Short (implode (lit "v30"))))
                            [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Seq")))))
                                      [Ident («namespace».Short (implode (lit "v29"))),
                                        Ident («namespace».Short (implode (lit "v32")))],
                                    Ident («namespace».Short (implode (lit "v28")))])]))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_1")))))
                  [Pvar (implode (lit "v44")), Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                Let (some (implode (lit "v41")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "data_live_compile"))),
                          Ident («namespace».Short (implode (lit "v42")))],
                      Ident («namespace».Short (implode (lit "v59")))])
                  (Mat (Ident («namespace».Short (implode (lit "v41"))))
                    [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                        Let (some (implode (lit "v38")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "data_live_compile"))),
                                  Ident («namespace».Short (implode (lit "v43")))],
                              Ident («namespace».Short (implode (lit "v59")))])
                          (Mat (Ident («namespace».Short (implode (lit "v38"))))
                            [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "If_1")))))
                                      [Ident («namespace».Short (implode (lit "v44"))),
                                        Ident («namespace».Short (implode (lit "v37"))),
                                        Ident («namespace».Short (implode (lit "v40")))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v44")))],
                                            Con none []],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "union_1"))),
                                                Ident («namespace».Short (implode (lit "v36")))],
                                            Ident («namespace».Short (implode (lit "v39")))]]])]))])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Makespace")))))
                  [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                Let (some (implode (lit "v45")))
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_wordProg"))
                              («namespace».Short (implode (lit "sptree_inter_2")))),
                          Ident («namespace».Short (implode (lit "v46")))],
                      Ident («namespace».Short (implode (lit "v59")))])
                  (Con none
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Makespace")))))
                        [Ident («namespace».Short (implode (lit "v47"))),
                          Ident («namespace».Short (implode (lit "v45")))],
                      Ident («namespace».Short (implode (lit "v45")))])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_1")))))
                  [Pvar (implode (lit "v48"))],
                Con none
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_1")))))
                      [Ident («namespace».Short (implode (lit "v48")))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v48")))],
                            Con none []],
                        Con (some («namespace».Short (implode (lit "Ln")))) []]]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_1")))))
                  [Pvar (implode (lit "v49"))],
                Con none
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Return_1")))))
                      [Ident («namespace».Short (implode (lit "v49")))],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_wordProg"))
                                («namespace».Short (implode (lit "sptree_list_insert")))),
                            Ident («namespace».Short (implode (lit "v49")))],
                        Con (some («namespace».Short (implode (lit "Ln")))) []]]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_1")))))
                  [],
                Con none
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_1")))))
                      [],
                    Ident («namespace».Short (implode (lit "v59")))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force")))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                Mat (Ident («namespace».Short (implode (lit "v57"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Force")))))
                            [Con (some («namespace».Short (implode (lit "None")))) [],
                              Ident («namespace».Short (implode (lit "v56"))),
                              Ident («namespace».Short (implode (lit "v55")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                      Ident («namespace».Short (implode (lit "v55")))],
                                  Con none []],
                              Con (some («namespace».Short (implode (lit "Ln")))) []]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v54"))],
                      Mat (Ident («namespace».Short (implode (lit "v54"))))
                        [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                            Let (some (implode (lit "v51")))
                              (App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "sptree_inter_2")))),
                                      Ident («namespace».Short (implode (lit "v52")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "delete_1"))),
                                          Ident («namespace».Short (implode (lit "v53")))],
                                      Ident («namespace».Short (implode (lit "v59")))]])
                              (Let (some (implode (lit "v50")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                            Ident («namespace».Short (implode (lit "v55")))],
                                        Con none []],
                                    Ident («namespace».Short (implode (lit "v51")))])
                                (Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Force")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con none
                                              [Ident («namespace».Short (implode (lit "v53"))),
                                                Ident («namespace».Short (implode (lit "v51")))]],
                                        Ident («namespace».Short (implode (lit "v56"))),
                                        Ident («namespace».Short (implode (lit "v55")))],
                                    Ident («namespace».Short (implode (lit "v50")))])))])])]))]
    (implode (lit "data_live_compile"))

/- HOL4: from_bviProg_env_15 = write «data_live_compile» data_live_compile_v from_bviProg_env_14 -/
def from_bviProg_env_15 : sem_env v :=
  write (implode (lit "data_live_compile")) data_live_compile_v from_bviProg_env_14

/- HOL4: bvi_to_data_optimise_v =
  Closure (merge_env from_bviProg_env_15 (merge_env from_dataProg_env_241 init_env)) «v1»
    (App Opapp
       [Var (Short «data_space_compile»);
        App Opapp
          [App Opapp
             [Var (Short «data_simp_simp»);
              App Opapp
                [Var (Short «fst»);
                 App Opapp [App Opapp [Var (Short «data_live_compile»); Var (Short «v1»)]; Con (SOME (Short «Ln»)) []]]];
           Con (SOME (Long «explorerProg» (Short «Skip_1»))) []]]) -/
def bvi_to_data_optimise_v : v :=
  Closure (merge_env from_bviProg_env_15 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "data_space_compile"))),
        App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "data_simp_simp"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "data_live_compile"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Con (some («namespace».Short (implode (lit "Ln")))) []]]],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Skip_1")))))
              []]])

/- HOL4: from_bviProg_env_16 = write «bvi_to_data_optimise» bvi_to_data_optimise_v from_bviProg_env_15 -/
def from_bviProg_env_16 : sem_env v :=
  write (implode (lit "bvi_to_data_optimise")) bvi_to_data_optimise_v from_bviProg_env_15

/- HOL4: bvi_to_data_compile_exp_v =
  Closure (merge_env from_bviProg_env_16 (merge_env from_dataProg_env_241 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «bvi_to_data_optimise»);
           App Opapp
             [Var (Short «fst»);
              App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «bvi_to_data_compile»); Var (Short «v1»)];
                          App Opapp [Var (Short «rich_list_count_list»); Var (Short «v1»)]];
                       App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]])) -/
def bvi_to_data_compile_exp_v : v :=
  Closure (merge_env from_bviProg_env_16 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "bvi_to_data_optimise"))),
          App Opapp
            [Ident («namespace».Short (implode (lit "fst"))),
              App Opapp
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvi_to_data_compile"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "rich_list_count_list"))),
                                  Ident («namespace».Short (implode (lit "v1")))]],
                          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: from_bviProg_env_17 = write «bvi_to_data_compile_exp» bvi_to_data_compile_exp_v from_bviProg_env_16 -/
def from_bviProg_env_17 : sem_env v :=
  write (implode (lit "bvi_to_data_compile_exp")) bvi_to_data_compile_exp_v from_bviProg_env_16

/- HOL4: bvi_to_data_compile_part_v =
  Closure (merge_env from_bviProg_env_17 (merge_env from_dataProg_env_241 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon NONE [Pvar «v6»; Pvar «v5»],
         Mat (Var (Short «v5»))
           [(Pcon NONE [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 Con NONE
                   [Var (Short «v6»);
                    Con NONE
                      [Var (Short «v4»);
                       Con NONE
                         [App Opapp
                            [App Opapp [Var (Short «bvi_to_data_compile_exp»); Var (Short «v4»)]; Var (Short «v2»)];
                          Var (Short «v1»)]]])])])]) -/
def bvi_to_data_compile_part_v : v :=
  Closure (merge_env from_bviProg_env_17 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v6"))),
                          Con none
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con none
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvi_to_data_compile_exp"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))]]])])])])

/- HOL4: from_bviProg_env_18 = write «bvi_to_data_compile_part» bvi_to_data_compile_part_v from_bviProg_env_17 -/
def from_bviProg_env_18 : sem_env v :=
  write (implode (lit "bvi_to_data_compile_part")) bvi_to_data_compile_part_v from_bviProg_env_17

/- HOL4: bvi_to_data_compile_prog_v =
  Closure (merge_env from_bviProg_env_18 (merge_env from_dataProg_env_241 init_env)) «v1»
    (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «bvi_to_data_compile_part»)]; Var (Short «v1»)]) -/
def bvi_to_data_compile_prog_v : v :=
  Closure (merge_env from_bviProg_env_18 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
            Ident («namespace».Short (implode (lit "bvi_to_data_compile_part")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_bviProg_env_19 = write «bvi_to_data_compile_prog» bvi_to_data_compile_prog_v from_bviProg_env_18 -/
def from_bviProg_env_19 : sem_env v :=
  write (implode (lit "bvi_to_data_compile_prog")) bvi_to_data_compile_prog_v from_bviProg_env_18

/- HOL4: backend_from_bvi_v =
  Closure (merge_env from_bviProg_env_19 (merge_env from_dataProg_env_241 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1») (App Opapp [Var (Short «bvi_to_data_compile_prog»); Var (Short «v4»)])
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Long «from_dataProg» (Short «backend_from_data»)); Var (Short «v2»)];
                    Var (Short «v3»)]; Var (Short «v1»)])))) -/
def backend_from_bvi_v : v :=
  Closure (merge_env from_bviProg_env_19 (merge_env from_dataProg_env_241 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "bvi_to_data_compile_prog"))),
              Ident («namespace».Short (implode (lit "v4")))])
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_dataProg"))
                          («namespace».Short (implode (lit "backend_from_data")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v3")))],
              Ident («namespace».Short (implode (lit "v1")))]))))

/- HOL4: from_bviProg_env_20 = write «backend_from_bvi» backend_from_bvi_v from_bviProg_env_19 -/
def from_bviProg_env_20 : sem_env v :=
  write (implode (lit "backend_from_bvi")) backend_from_bvi_v from_bviProg_env_19

/- HOL4: from_bviProg_env_21 = write_mod «from_bviProg» from_bviProg_env_20 from_dataProg_env_241 -/
def from_bviProg_env_21 : sem_env v :=
  write_mod (implode (lit "from_bviProg")) from_bviProg_env_20 from_dataProg_env_241

end from_bviProg
