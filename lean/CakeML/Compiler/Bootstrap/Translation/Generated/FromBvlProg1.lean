import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.BviTailrec
import CakeML.Compiler.Backend.BviTmc
import CakeML.Compiler.Backend.BvlToBvi
import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.FromBviProg
import CakeML.Compiler.Bootstrap.Translation.FromBvlProg
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.BackendMetadataSizes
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
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBviProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_bvlProg
open HOL
open ast (Andalso App Arith BoolT Compare Con Equality Fun Geq Gt Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Plit Pvar RoundDown StrLit Test arith div_round lop op opb pat prim_type test)
open backend_common (bvl_num_stubs bvl_to_bvi_namespaces cons_tag false_tag nil_tag true_tag)
open bvi_tailrec (assoc_op dummy v_ty)
open bvi_tmc (CallBlock RCall call_block)
open bvl_to_bvi (AllocGlobal_code ConcatByte_code ConcatByte_location FromListByte_code FromListByte_location InitGlobals_max ListLength_code ListLength_location SumListLength_code SumListLength_location ToListByte_code ToListByte_location)
open db_vars (Shift Var db_var_set)
open explorerProg (BVI_EXP_TYPE)
open from_bviProg (from_bviProg_env_21)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM PAIR_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)

/- HOL4: bvl_const_dest_simple_v =
  Closure (merge_env empty_env (merge_env from_bviProg_env_21 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Op»)))
           [Pcon (SOME (Long «explorerProg» (Short «Intop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v3»]]; Pcon (SOME (Short «[]»)) []],
         Con (SOME (Short «Some»)) [Var (Short «v3»)]); (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def bvl_const_dest_simple_v : v :=
  Closure (merge_env empty_env (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Pvar (implode (lit "v3"))]],
              Pcon (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env = write «bvl_const_dest_simple» bvl_const_dest_simple_v empty_env -/
def from_bvlProg_env : sem_env v :=
  write (implode (lit "bvl_const_dest_simple")) bvl_const_dest_simple_v empty_env

/- HOL4: bvl_const_dest_equalint_v =
  Closure (merge_env from_bvlProg_env (merge_env from_bviProg_env_21 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Equalconst»)))
              [Pcon (SOME (Long «explorerProg» (Short «Int_1»))) [Pvar «v3»]]],
         Con (SOME (Short «Some»)) [Var (Short «v3»)]); (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def bvl_const_dest_equalint_v : v :=
  Closure (merge_env from_bvlProg_env (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equalconst")))))
                [Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
                    [Pvar (implode (lit "v3"))]]],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_0 = write «bvl_const_dest_equalint» bvl_const_dest_equalint_v from_bvlProg_env -/
def from_bvlProg_env_0 : sem_env v :=
  write (implode (lit "bvl_const_dest_equalint")) bvl_const_dest_equalint_v from_bvlProg_env

/- HOL4: bvl_const_case_op_const_v =
  Closure (merge_env from_bvlProg_env_0 (merge_env from_bviProg_env_21 init_env)) «v19»
    (Mat (Var (Short «v19»))
       [(Pcon (SOME (Long «explorerProg» (Short «Op»)))
           [Pvar «v14»;
            Pcon (SOME (Short «::»))
              [Pvar «v12»;
               Pcon (SOME (Short «::»))
                 [Pcon (SOME (Long «explorerProg» (Short «Op»)))
                    [Pcon (SOME (Long «explorerProg» (Short «Intop»)))
                       [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v11»]]; Pcon (SOME (Short «[]»)) []];
                  Pcon (SOME (Short «[]»)) []]]],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v14»); Con NONE [Var (Short «v12»); Var (Short «v11»)]]]);
        (Pvar «v18»,Con (SOME (Short «None»)) [])]) -/
def bvl_const_case_op_const_v : v :=
  Closure (merge_env from_bvlProg_env_0 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v19"))
    (Mat (Ident («namespace».Short (implode (lit "v19"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Pvar (implode (lit "v14")),
              Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v12")),
                  Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                        [Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Const_2")))))
                                [Pvar (implode (lit "v11"))]],
                          Pcon (some («namespace».Short (implode (lit "[]")))) []],
                      Pcon (some («namespace».Short (implode (lit "[]")))) []]]],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v14"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "v12"))),
                      Ident («namespace».Short (implode (lit "v11")))]]]),
        (Pvar (implode (lit "v18")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_1 = write «bvl_const_case_op_const» bvl_const_case_op_const_v from_bvlProg_env_0 -/
def from_bvlProg_env_1 : sem_env v :=
  write (implode (lit "bvl_const_case_op_const")) bvl_const_case_op_const_v from_bvlProg_env_0

/- HOL4: bvl_const_smartop_flip_v =
  Closure (merge_env from_bvlProg_env_1 (merge_env from_bviProg_env_21 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (Mat (App Opapp [Var (Short «bvl_const_dest_simple»); Var (Short «v8»)])
             [(Pcon (SOME (Short «Some»)) [Pvar «v3»],
               If
                 (App Opapp
                    [App Opapp [Var (Short «bool_in»); Var (Short «v7»)];
                     App Opapp
                       [Var (Short «list_list_to_set»);
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Intop»)))
                             [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                [Con (SOME (Long «explorerProg» (Short «Mult»))) []]; Con (SOME (Short «[]»)) []]]]])
                 (Con NONE [Var (Short «v7»); Con NONE [Var (Short «v9»); Var (Short «v8»)]])
                 (If
                    (App Equality
                       [Var (Short «v7»);
                        Con (SOME (Long «explorerProg» (Short «Intop»)))
                          [Con (SOME (Long «explorerProg» (Short «Sub_2»))) []]])
                    (Con NONE
                       [Con (SOME (Long «explorerProg» (Short «Intop»)))
                          [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                        Con NONE
                          [Var (Short «v9»);
                           Con (SOME (Long «explorerProg» (Short «Op»)))
                             [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                [Con (SOME (Long «explorerProg» (Short «Const_2»)))
                                   [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v3»)]]];
                              Con (SOME (Short «[]»)) []]]])
                    (Con NONE [Var (Short «v7»); Con NONE [Var (Short «v8»); Var (Short «v9»)]])));
              (Pvar «v6»,Con NONE [Var (Short «v7»); Con NONE [Var (Short «v8»); Var (Short «v9»)]])]))) -/
def bvl_const_smartop_flip_v : v :=
  Closure (merge_env from_bvlProg_env_1 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (Mat
          (App Opapp
            [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
              Ident («namespace».Short (implode (lit "v8")))])
          [(Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
              If
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bool_in"))),
                        Ident («namespace».Short (implode (lit "v7")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "list_list_to_set"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Intop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Add_2")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Mult")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                (Con none
                  [Ident («namespace».Short (implode (lit "v7"))),
                    Con none
                      [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))]])
                (If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Sub_2")))))
                            []]])
                  (Con none
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Add_2")))))
                            []],
                      Con none
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [App (Arith ast.Sub IntT)
                                        [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v3")))]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])
                  (Con none
                    [Ident («namespace».Short (implode (lit "v7"))),
                      Con none
                        [Ident («namespace».Short (implode (lit "v8"))),
                          Ident («namespace».Short (implode (lit "v9")))]]))),
            (Pvar (implode (lit "v6")),
              Con none
                [Ident («namespace».Short (implode (lit "v7"))),
                  Con none
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Ident («namespace».Short (implode (lit "v9")))]])])))

/- HOL4: from_bvlProg_env_2 = write «bvl_const_smartop_flip» bvl_const_smartop_flip_v from_bvlProg_env_1 -/
def from_bvlProg_env_2 : sem_env v :=
  write (implode (lit "bvl_const_smartop_flip")) bvl_const_smartop_flip_v from_bvlProg_env_1

/- HOL4: NUM true_tag backend_common_true_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_2 (merge_env from_bviProg_env_21 init_env))
      (Lit (IntLit 1)) (build_state (refs ++ refs') po') backend_common_true_tag_v ∧
    (no_change_refs (Lit (IntLit 1)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_true_tag_v : v := (HOL.Aux.specPick fun x => NUM true_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_2 (merge_env from_bviProg_env_21 init_env))
          (Lit (IntLit (int_of_num 1))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 1))) → refs' = [])).val

/- HOL4: from_bvlProg_env_3 = write «backend_common_true_tag» backend_common_true_tag_v from_bvlProg_env_2 -/
def from_bvlProg_env_3 : sem_env v :=
  write (implode (lit "backend_common_true_tag")) backend_common_true_tag_v from_bvlProg_env_2

/- HOL4: NUM false_tag backend_common_false_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_bvlProg_env_3 (merge_env from_bviProg_env_21 init_env))
      (Lit (IntLit 0)) (build_state (refs ++ refs') po') backend_common_false_tag_v ∧
    (no_change_refs (Lit (IntLit 0)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_false_tag_v : v := (HOL.Aux.specPick fun x => NUM false_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_bvlProg_env_3 (merge_env from_bviProg_env_21 init_env))
          (Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: from_bvlProg_env_4 = write «backend_common_false_tag» backend_common_false_tag_v from_bvlProg_env_3 -/
def from_bvlProg_env_4 : sem_env v :=
  write (implode (lit "backend_common_false_tag")) backend_common_false_tag_v from_bvlProg_env_3

/- HOL4: backend_common_bool_to_tag_v =
  Closure (merge_env from_bvlProg_env_4 (merge_env from_bviProg_env_21 init_env)) «v1»
    (If (Var (Short «v1»)) (Var (Short «backend_common_true_tag»)) (Var (Short «backend_common_false_tag»))) -/
def backend_common_bool_to_tag_v : v :=
  Closure (merge_env from_bvlProg_env_4 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (If (Ident («namespace».Short (implode (lit "v1"))))
      (Ident («namespace».Short (implode (lit "backend_common_true_tag"))))
      (Ident («namespace».Short (implode (lit "backend_common_false_tag")))))

/- HOL4: from_bvlProg_env_5 = write «backend_common_bool_to_tag» backend_common_bool_to_tag_v from_bvlProg_env_4 -/
def from_bvlProg_env_5 : sem_env v :=
  write (implode (lit "backend_common_bool_to_tag")) backend_common_bool_to_tag_v from_bvlProg_env_4

/- HOL4: bvl_bool_v =
  Closure (merge_env from_bvlProg_env_5 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op»)))
       [Con (SOME (Long «explorerProg» (Short «Blockop»)))
          [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
             [App Opapp [Var (Short «backend_common_bool_to_tag»); Var (Short «v1»)]]]; Con (SOME (Short «[]»)) []]) -/
def bvl_bool_v : v :=
  Closure (merge_env from_bvlProg_env_5 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
      [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "backend_common_bool_to_tag"))),
                    Ident («namespace».Short (implode (lit "v1")))]]],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_bvlProg_env_6 = write «bvl_bool» bvl_bool_v from_bvlProg_env_5 -/
def from_bvlProg_env_6 : sem_env v := write (implode (lit "bvl_bool")) bvl_bool_v from_bvlProg_env_5

/- HOL4: <pretty text omitted: 106929 term nodes> -/
def bvl_const_smartop2_v : v :=
  Closure (merge_env from_bvlProg_env_6 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v89"))
    (Mat (Ident («namespace».Short (implode (lit "v89"))))
      [(Pcon none [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
          Mat (Ident («namespace».Short (implode (lit "v87"))))
            [(Pcon none [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                Let (some (implode (lit "v82")))
                  (Fun (implode (lit "v84"))
                    (Fun (implode (lit "v83"))
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v83"))), Lit (IntLit (int_of_num 0))])
                        (Ident («namespace».Short (implode (lit "v84"))))
                        (Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Intop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Add_2")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v84"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Ident («namespace».Short (implode (lit "v83")))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]))))
                  (Let (some (implode (lit "v61")))
                    (Fun (implode (lit "v81"))
                      (Fun (implode (lit "v80"))
                        (Let (some (implode (lit "v79")))
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Add_2")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v81"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v80"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
                          (Mat
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                Ident («namespace».Short (implode (lit "v80")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Ident («namespace».Short (implode (lit "v79")))),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v71"))],
                                      Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                            Ident («namespace».Short (implode (lit "v80")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Ident («namespace».Short (implode (lit "v79")))),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v70"))],
                                            Mat (Ident («namespace».Short (implode (lit "v70"))))
                                              [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v68"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                                                        Mat (Ident («namespace».Short (implode (lit "v71"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v65")),
                                                                  Pvar (implode (lit "v64"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v64"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v63")),
                                                                        Pvar (implode (lit "v62"))],
                                                                    If
                                                                      (Log Andalso
                                                                        (App Equality
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v65"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Intop")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Add_2")))))
                                                                                  []]])
                                                                        (App Equality
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v69"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Intop")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Add_2")))))
                                                                                  []]]))
                                                                      (App Opapp
                                                                        [App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v82"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Op")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Intop")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Add_2")))))
                                                                                        []],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v63"))),
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v67"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []]]]],
                                                                          App (Arith ast.Add IntT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v66"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v62")))]])
                                                                      (If
                                                                        (Log Andalso
                                                                          (App Equality
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v65"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Add_2")))))
                                                                                    []]])
                                                                          (App Equality
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v69"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Sub_2")))))
                                                                                    []]]))
                                                                        (Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short (implode (lit "Op")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Intop")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Sub_2")))))
                                                                                  []],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Op")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Intop")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Sub_2")))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v63"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v67"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Op")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Intop")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Const_2")))))
                                                                                              [App (Arith ast.Add IntT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v66"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v62")))]]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]])
                                                                        (If
                                                                          (Log Andalso
                                                                            (App Equality
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v65"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Sub_2")))))
                                                                                      []]])
                                                                            (App Equality
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v69"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Add_2")))))
                                                                                      []]]))
                                                                          (App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v82"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Op")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Intop")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Sub_2")))))
                                                                                            []],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v63"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v67"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]]],
                                                                              App (Arith ast.Add IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v66"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v62")))]])
                                                                          (Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v79")))))))])])])])])]),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v78"))],
                                Mat
                                  (App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                      Ident («namespace».Short (implode (lit "v81")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                            Ident («namespace».Short (implode (lit "v81")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "v82"))),
                                                    Ident («namespace».Short (implode (lit "v81")))],
                                                Ident («namespace».Short (implode (lit "v78")))]),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v72"))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Intop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Const_2")))))
                                                      [App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v78"))),
                                                            Ident («namespace».Short (implode (lit "v72")))]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []])]),
                                    (Pcon (some («namespace».Short (implode (lit "Some"))))
                                        [Pvar (implode (lit "v77"))],
                                      Mat (Ident («namespace».Short (implode (lit "v77"))))
                                        [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                            Mat (Ident («namespace».Short (implode (lit "v75"))))
                                              [(Pcon none [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                                  If
                                                    (App Equality
                                                      [Ident («namespace».Short (implode (lit "v76"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Intop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Add_2")))))
                                                              []]])
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "v82"))),
                                                            Ident («namespace».Short (implode (lit "v74")))],
                                                        App (Arith ast.Add IntT)
                                                          [Ident («namespace».Short (implode (lit "v78"))),
                                                            Ident («namespace».Short (implode (lit "v73")))]])
                                                    (If
                                                      (App Equality
                                                        [Ident («namespace».Short (implode (lit "v76"))),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Sub_2")))))
                                                                []]])
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Op")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Sub_2")))))
                                                                []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v74"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Op")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Intop")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [App (Arith ast.Add IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v78"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v73")))]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]])
                                                      (Ident («namespace».Short (implode (lit "v79"))))))])])])]))))
                    (Let (some (implode (lit "v40")))
                      (Fun (implode (lit "v60"))
                        (Fun (implode (lit "v59"))
                          (Let (some (implode (lit "v58")))
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Sub_2")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v60"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v59"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
                            (Mat
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                  Ident («namespace».Short (implode (lit "v59")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                        Ident («namespace».Short (implode (lit "v60")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Ident («namespace».Short (implode (lit "v58")))),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v50"))],
                                        Mat
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                              Ident («namespace».Short (implode (lit "v59")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Ident («namespace».Short (implode (lit "v58")))),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v49"))],
                                              Mat (Ident («namespace».Short (implode (lit "v49"))))
                                                [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v47"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v50"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v44")),
                                                                    Pvar (implode (lit "v43"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v43"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v42")),
                                                                          Pvar (implode (lit "v41"))],
                                                                      If
                                                                        (Log Andalso
                                                                          (App Equality
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v44"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Add_2")))))
                                                                                    []]])
                                                                          (App Equality
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v48"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Add_2")))))
                                                                                    []]]))
                                                                        (Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short (implode (lit "Op")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Intop")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Add_2")))))
                                                                                  []],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Op")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Intop")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Sub_2")))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v42"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v46"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "[]"))))
                                                                                              []]]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Op")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Intop")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "Const_2")))))
                                                                                              [App (Arith ast.Sub IntT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v45"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v41")))]]],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]])
                                                                        (If
                                                                          (Log Andalso
                                                                            (App Equality
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v44"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Add_2")))))
                                                                                      []]])
                                                                            (App Equality
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v48"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Sub_2")))))
                                                                                      []]]))
                                                                          (Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Op")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Sub_2")))))
                                                                                    []],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Op")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Intop")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Add_2")))))
                                                                                            []],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "::"))))
                                                                                        [Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v42"))),
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v46"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "[]"))))
                                                                                                []]]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Op")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Intop")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "explorerProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "Const_2")))))
                                                                                                [App
                                                                                                    (Arith ast.Sub IntT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v45"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v41")))]]],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "[]"))))
                                                                                            []],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]])
                                                                          (If
                                                                            (Log Andalso
                                                                              (App Equality
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v44"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Intop")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Sub_2")))))
                                                                                        []]])
                                                                              (App Equality
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v48"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Intop")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Add_2")))))
                                                                                        []]]))
                                                                            (App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v82"))),
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Op")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "explorerProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Intop")))))
                                                                                          [Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Add_2")))))
                                                                                              []],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v42"))),
                                                                                            Con
                                                                                              (some
                                                                                                («namespace».Short
                                                                                                  (implode (lit "::"))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v46"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "[]"))))
                                                                                                  []]]]],
                                                                                App (Arith ast.Sub IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v45"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v41")))]])
                                                                            (Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v58")))))))])])])])])]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v57"))],
                                  Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                        Ident («namespace».Short (implode (lit "v60")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Mat
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                              Ident («namespace».Short (implode (lit "v60")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Ident («namespace».Short (implode (lit "v58")))),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v51"))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Intop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Const_2")))))
                                                        [App (Arith ast.Sub IntT)
                                                            [Ident («namespace».Short (implode (lit "v57"))),
                                                              Ident («namespace».Short (implode (lit "v51")))]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []])]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v56"))],
                                        Mat (Ident («namespace».Short (implode (lit "v56"))))
                                          [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                              Mat (Ident («namespace».Short (implode (lit "v54"))))
                                                [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                                    If
                                                      (App Equality
                                                        [Ident («namespace».Short (implode (lit "v55"))),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Add_2")))))
                                                                []]])
                                                      (Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Op")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Sub_2")))))
                                                                []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v53"))),
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Op")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Intop")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Const_2")))))
                                                                            [App (Arith ast.Sub IntT)
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v57"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v52")))]]],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]])
                                                      (If
                                                        (App Equality
                                                          [Ident («namespace».Short (implode (lit "v55"))),
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Sub_2")))))
                                                                  []]])
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "v82"))),
                                                                Ident («namespace».Short (implode (lit "v53")))],
                                                            App (Arith ast.Sub IntT)
                                                              [Ident («namespace».Short (implode (lit "v57"))),
                                                                Ident («namespace».Short (implode (lit "v52")))]])
                                                        (Ident («namespace».Short (implode (lit "v58"))))))])])])]))))
                      (Let (some (implode (lit "v19")))
                        (Fun (implode (lit "v39"))
                          (Fun (implode (lit "v38"))
                            (Let (some (implode (lit "v37")))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Mult")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v39"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v38"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Mat
                                (App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                    Ident («namespace».Short (implode (lit "v38")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                          Ident («namespace».Short (implode (lit "v39")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Ident («namespace».Short (implode (lit "v37")))),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v29"))],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                                Ident («namespace».Short (implode (lit "v38")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Ident («namespace».Short (implode (lit "v37")))),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v28"))],
                                                Mat (Ident («namespace».Short (implode (lit "v28"))))
                                                  [(Pcon none [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v26"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v29"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v23")),
                                                                      Pvar (implode (lit "v22"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v22"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v21")),
                                                                            Pvar (implode (lit "v20"))],
                                                                        If
                                                                          (Log Andalso
                                                                            (App Equality
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v23"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Mult")))))
                                                                                      []]])
                                                                            (App Equality
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v27"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intop")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "explorerProg"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Mult")))))
                                                                                      []]]))
                                                                          (Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Op")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Mult")))))
                                                                                    []],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Op")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Intop")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Const_2")))))
                                                                                            [App (Arith ast.Mul IntT)
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v24"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v20")))]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "::"))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode
                                                                                              (lit "explorerProg"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "Op")))))
                                                                                        [Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "explorerProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Intop")))))
                                                                                            [Con
                                                                                                (some
                                                                                                  («namespace».Long
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "explorerProg"))
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Mult")))))
                                                                                                []],
                                                                                          Con
                                                                                            (some
                                                                                              («namespace».Short
                                                                                                (implode (lit "::"))))
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v21"))),
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "::"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v25"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "[]"))))
                                                                                                    []]]],
                                                                                      Con
                                                                                        (some
                                                                                          («namespace».Short
                                                                                            (implode (lit "[]"))))
                                                                                        []]]])
                                                                          (Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v37")))))])])])])])]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v36"))],
                                    Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_const_case_op_const"))),
                                          Ident («namespace».Short (implode (lit "v39")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                                Ident («namespace».Short (implode (lit "v39")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                If
                                                  (App (Test ast.Equal IntT)
                                                    [Ident («namespace».Short (implode (lit "v36"))),
                                                      Lit (IntLit (int_of_num 1))])
                                                  (Ident («namespace».Short (implode (lit "v39"))))
                                                  (If
                                                    (App (Test ast.Equal IntT)
                                                      [Ident («namespace».Short (implode (lit "v36"))),
                                                        Lit (IntLit (-int_of_num 1))])
                                                    (App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "v40"))),
                                                            Ident («namespace».Short (implode (lit "v39")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 0))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Ident («namespace».Short (implode (lit "v37")))))),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v30"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [App (Arith ast.Mul IntT)
                                                              [Ident («namespace».Short (implode (lit "v36"))),
                                                                Ident («namespace».Short (implode (lit "v30")))]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []])]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v35"))],
                                          Mat (Ident («namespace».Short (implode (lit "v35"))))
                                            [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                Mat (Ident («namespace».Short (implode (lit "v33"))))
                                                  [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                                                      If
                                                        (App Equality
                                                          [Ident («namespace».Short (implode (lit "v34"))),
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Mult")))))
                                                                  []]])
                                                        (Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Mult")))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v32"))),
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Op")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Intop")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Const_2")))))
                                                                              [App (Arith ast.Mul IntT)
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v36"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v31")))]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]])
                                                        (Ident («namespace».Short (implode (lit "v37")))))])])])]))))
                        (Let (some (implode (lit "v18")))
                          (Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Ident («namespace».Short (implode (lit "v88"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v86"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v85"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
                          (If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v88"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Add_2")))))
                                      []]])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "v61"))),
                                    Ident («namespace».Short (implode (lit "v86")))],
                                Ident («namespace».Short (implode (lit "v85")))])
                            (If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v88"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Sub_2")))))
                                        []]])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "v40"))),
                                      Ident («namespace».Short (implode (lit "v86")))],
                                  Ident («namespace».Short (implode (lit "v85")))])
                              (If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v88"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Mult")))))
                                          []]])
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "v19"))),
                                        Ident («namespace».Short (implode (lit "v86")))],
                                    Ident («namespace».Short (implode (lit "v85")))])
                                (If
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bool_in"))),
                                          Ident («namespace».Short (implode (lit "v88")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "list_list_to_set"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Intop")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Div_2")))))
                                                    []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Intop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Mod")))))
                                                        []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Intop")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Less_2")))))
                                                            []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Lesseq")))))
                                                                []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Intop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Greater_1")))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Intop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Greatereq")))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]]]]]])
                                  (Mat
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                        Ident («namespace».Short (implode (lit "v86")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Ident («namespace».Short (implode (lit "v18")))),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v13"))],
                                        Mat
                                          (App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                              Ident («namespace».Short (implode (lit "v85")))])
                                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                              Ident («namespace».Short (implode (lit "v18")))),
                                            (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                [Pvar (implode (lit "v12"))],
                                              Mat (Ident («namespace».Short (implode (lit "v88"))))
                                                [(Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Label")))))
                                                      [Pvar (implode (lit "v1"))],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Ffi")))))
                                                      [Pvar (implode (lit "v2"))],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Pvar (implode (lit "v6"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                      [(Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Pvar (implode (lit "v3"))],
                                                          Ident («namespace».Short (implode (lit "v18")))),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Add_2")))))
                                                            [],
                                                          Ident («namespace».Short (implode (lit "v18")))),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Sub_2")))))
                                                            [],
                                                          Ident («namespace».Short (implode (lit "v18")))),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Mult")))))
                                                            [],
                                                          Ident («namespace».Short (implode (lit "v18")))),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Div_2")))))
                                                            [],
                                                          If
                                                            (App (Test ast.Equal IntT)
                                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Ident («namespace».Short (implode (lit "v18"))))
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Op")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Intop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
                                                                      [App (Arith (ast.Div RoundDown) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v12"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v13")))]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []])),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Mod")))))
                                                            [],
                                                          If
                                                            (App (Test ast.Equal IntT)
                                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Ident («namespace».Short (implode (lit "v18"))))
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Op")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Intop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Const_2")))))
                                                                      [App (Arith (ast.Mod RoundDown) IntT)
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v12"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v13")))]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []])),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Less_2")))))
                                                            [],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "bvl_bool"))),
                                                              App (Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                                  Ident («namespace».Short (implode (lit "v13")))]]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Lesseq")))))
                                                            [],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "bvl_bool"))),
                                                              App (Test (Compare Leq) IntT)
                                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                                  Ident («namespace».Short (implode (lit "v13")))]]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Greater_1")))))
                                                            [],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "bvl_bool"))),
                                                              App (Test (Compare Gt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                                  Ident («namespace».Short (implode (lit "v13")))]]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Greatereq")))))
                                                            [],
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "bvl_bool"))),
                                                              App (Test (Compare Geq) IntT)
                                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                                  Ident («namespace».Short (implode (lit "v13")))]]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Issmallnum")))))
                                                            [Pvar (implode (lit "v4"))],
                                                          Ident («namespace».Short (implode (lit "v18")))),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Smallnum")))))
                                                            [Pvar (implode (lit "v5"))],
                                                          Ident («namespace».Short (implode (lit "v18"))))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Wordop")))))
                                                      [Pvar (implode (lit "v7"))],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Pvar (implode (lit "v8"))],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Globop")))))
                                                      [Pvar (implode (lit "v9"))],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Memop")))))
                                                      [Pvar (implode (lit "v10"))],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Install")))))
                                                      [],
                                                    Ident («namespace».Short (implode (lit "v18")))),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Thunkop")))))
                                                      [Pvar (implode (lit "v11"))],
                                                    Ident («namespace».Short (implode (lit "v18"))))])])])
                                  (If
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v88"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Blockop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Equal_2")))))
                                              []]])
                                    (Mat
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                          Ident («namespace».Short (implode (lit "v86")))])
                                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                                Ident («namespace».Short (implode (lit "v85")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Ident («namespace».Short (implode (lit "v18")))),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v14"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Equalconst")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Int_1")))))
                                                              [Ident («namespace».Short (implode (lit "v14")))]]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v86"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                                        (Pcon (some («namespace».Short (implode (lit "Some"))))
                                            [Pvar (implode (lit "v16"))],
                                          Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                                Ident («namespace».Short (implode (lit "v85")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Equalconst")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Int_1")))))
                                                              [Ident («namespace».Short (implode (lit "v16")))]]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v85"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v15"))],
                                                App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvl_bool"))),
                                                    App (Test ast.Equal IntT)
                                                      [Ident («namespace».Short (implode (lit "v15"))),
                                                        Ident («namespace».Short (implode (lit "v16")))]])])])
                                    (If
                                      (App Equality
                                        [Ident («namespace».Short (implode (lit "v88"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Memop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "El_1")))))
                                                []]])
                                      (Mat
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                                            Ident («namespace».Short (implode (lit "v86")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Ident («namespace».Short (implode (lit "v18")))),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v17"))],
                                            If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Ident («namespace».Short (implode (lit "v18"))))
                                              (Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Blockop")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Elemat")))))
                                                        [Ident («namespace».Short (implode (lit "v17")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v85"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]))])
                                      (Ident («namespace».Short (implode (lit "v18")))))))))))))))])])

/- HOL4: from_bvlProg_env_7 = write «bvl_const_smartop2» bvl_const_smartop2_v from_bvlProg_env_6 -/
def from_bvlProg_env_7 : sem_env v :=
  write (implode (lit "bvl_const_smartop2")) bvl_const_smartop2_v from_bvlProg_env_6

/- HOL4: bvl_const_smartop1_v =
  Closure (merge_env from_bvlProg_env_7 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v4»
       (Mat (App Opapp [Var (Short «bvl_const_dest_equalint»); Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],
            Con (SOME (Long «explorerProg» (Short «Op»)))
              [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]);
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat (App Opapp [Var (Short «bvl_const_dest_simple»); Var (Short «v4»)])
              [(Pcon (SOME (Short «None»)) [],
                Con (SOME (Long «explorerProg» (Short «Op»)))
                  [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                App Opapp [Var (Short «bvl_bool»); App (Test Equal IntT) [Var (Short «v1»); Var (Short «v2»)]])])])) -/
def bvl_const_smartop1_v : v :=
  Closure (merge_env from_bvlProg_env_7 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [Ident («namespace».Short (implode (lit "bvl_const_dest_equalint"))),
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
              [Ident («namespace».Short (implode (lit "v3"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v4"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "bvl_const_dest_simple"))),
                  Ident («namespace».Short (implode (lit "v4")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_bool"))),
                      App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Ident («namespace».Short (implode (lit "v2")))]])])]))

/- HOL4: from_bvlProg_env_8 = write «bvl_const_smartop1» bvl_const_smartop1_v from_bvlProg_env_7 -/
def from_bvlProg_env_8 : sem_env v :=
  write (implode (lit "bvl_const_smartop1")) bvl_const_smartop1_v from_bvlProg_env_7

/- HOL4: bvl_const_smartop_v =
  Closure (merge_env from_bvlProg_env_8 (merge_env from_bviProg_env_21 init_env)) «v16»
    (Fun «v17»
       (Mat (Var (Short «v17»))
          [(Pcon (SOME (Short «::»)) [Pvar «v8»; Pcon (SOME (Short «::»)) [Pvar «v7»; Pcon (SOME (Short «[]»)) []]],
            App Opapp
              [Var (Short «bvl_const_smartop2»);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «bvl_const_smartop_flip»); Var (Short «v16»)]; Var (Short «v8»)];
                  Var (Short «v7»)]]);
           (Pcon (SOME (Short «::»)) [Pvar «v12»; Pcon (SOME (Short «[]»)) []],
            App Opapp [App Opapp [Var (Short «bvl_const_smartop1»); Var (Short «v16»)]; Var (Short «v12»)]);
           (Pvar «v15»,Con (SOME (Long «explorerProg» (Short «Op»))) [Var (Short «v16»); Var (Short «v17»)])])) -/
def bvl_const_smartop_v : v :=
  Closure (merge_env from_bvlProg_env_8 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v16"))
    (Fun (implode (lit "v17"))
      (Mat (Ident («namespace».Short (implode (lit "v17"))))
        [(Pcon (some («namespace».Short (implode (lit "::"))))
              [Pvar (implode (lit "v8")),
                Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v7")), Pcon (some («namespace».Short (implode (lit "[]")))) []]],
            App Opapp
              [Ident («namespace».Short (implode (lit "bvl_const_smartop2"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_const_smartop_flip"))),
                            Ident («namespace».Short (implode (lit "v16")))],
                        Ident («namespace».Short (implode (lit "v8")))],
                    Ident («namespace».Short (implode (lit "v7")))]]),
          (Pcon (some («namespace».Short (implode (lit "::"))))
              [Pvar (implode (lit "v12")), Pcon (some («namespace».Short (implode (lit "[]")))) []],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_const_smartop1"))),
                    Ident («namespace».Short (implode (lit "v16")))],
                Ident («namespace».Short (implode (lit "v12")))]),
          (Pvar (implode (lit "v15")),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
              [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v17")))])]))

/- HOL4: from_bvlProg_env_9 = write «bvl_const_smartop» bvl_const_smartop_v from_bvlProg_env_8 -/
def from_bvlProg_env_9 : sem_env v :=
  write (implode (lit "bvl_const_smartop")) bvl_const_smartop_v from_bvlProg_env_8

/- HOL4: bvl_const_extract_v =
  Closure (merge_env from_bvlProg_env_9 (merge_env from_bviProg_env_21 init_env)) «v19»
    (Fun «v20»
       (Mat (Var (Short «v19»))
          [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v3»],
            Con (SOME (Short «Some»))
              [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                 [App (Arith Add IntT)
                    [App (Arith Add IntT)
                       [Var (Short «v3»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v20»)]];
                     Lit (IntLit 1)]]]);
           (Pcon (SOME (Long «explorerProg» (Short «Op»)))
              [Pcon (SOME (Long «explorerProg» (Short «Intop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v11»]]; Pvar «v10»],
            Con (SOME (Short «Some»))
              [Con (SOME (Long «explorerProg» (Short «Op»)))
                 [Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v11»)]];
                  Con (SOME (Short «[]»)) []]]);
           (Pcon (SOME (Long «explorerProg» (Short «Op»)))
              [Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
                 [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v15»]]; Pcon (SOME (Short «[]»)) []],
            Con (SOME (Short «Some»))
              [Con (SOME (Long «explorerProg» (Short «Op»)))
                 [Con (SOME (Long «explorerProg» (Short «Blockop»)))
                    [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Var (Short «v15»)]]; Con (SOME (Short «[]»)) []]]);
           (Pvar «v18»,Con (SOME (Short «None»)) [])])) -/
def bvl_const_extract_v : v :=
  Closure (merge_env from_bvlProg_env_9 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v19"))
    (Fun (implode (lit "v20"))
      (Mat (Ident («namespace».Short (implode (lit "v19"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
              [Pvar (implode (lit "v3"))],
            Con (some («namespace».Short (implode (lit "Some"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                  [App (Arith ast.Add IntT)
                      [App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v3"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v20")))]],
                        Lit (IntLit (int_of_num 1))]]]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
              [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                  [Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                      [Pvar (implode (lit "v11"))]],
                Pvar (implode (lit "v10"))],
            Con (some («namespace».Short (implode (lit "Some"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Const_2")))))
                          [Ident («namespace».Short (implode (lit "v11")))]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
              [Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                  [Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                      [Pvar (implode (lit "v15"))]],
                Pcon (some («namespace».Short (implode (lit "[]")))) []],
            Con (some («namespace».Short (implode (lit "Some"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Cons_1")))))
                          [Ident («namespace».Short (implode (lit "v15")))]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
          (Pvar (implode (lit "v18")), Con (some («namespace».Short (implode (lit "None")))) [])]))

/- HOL4: from_bvlProg_env_10 = write «bvl_const_extract» bvl_const_extract_v from_bvlProg_env_9 -/
def from_bvlProg_env_10 : sem_env v :=
  write (implode (lit "bvl_const_extract")) bvl_const_extract_v from_bvlProg_env_9

/- HOL4: bvl_const_extract_list_v =
  Recclosure (merge_env from_bvlProg_env_10 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_const_extract_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [App Opapp [Var (Short «bvl_const_extract»); Var (Short «v2»)]; Var (Short «v1»)];
             App Opapp [Var (Short «bvl_const_extract_list»); Var (Short «v1»)]])])] «bvl_const_extract_list» -/
def bvl_const_extract_list_v : v :=
  Recclosure (merge_env from_bvlProg_env_10 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_const_extract_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_const_extract"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_const_extract_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "bvl_const_extract_list"))

/- HOL4: from_bvlProg_env_11 = write «bvl_const_extract_list» bvl_const_extract_list_v from_bvlProg_env_10 -/
def from_bvlProg_env_11 : sem_env v :=
  write (implode (lit "bvl_const_extract_list")) bvl_const_extract_list_v from_bvlProg_env_10

/- HOL4: bvl_const_delete_var_v =
  Closure (merge_env from_bvlProg_env_11 (merge_env from_bviProg_env_21 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v3»],
         Con (SOME (Long «explorerProg» (Short «Op»)))
           [Con (SOME (Long «explorerProg» (Short «Intop»)))
              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]);
        (Pvar «v6»,Var (Short «v6»))]) -/
def bvl_const_delete_var_v : v :=
  Closure (merge_env from_bvlProg_env_11 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 0))]],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pvar (implode (lit "v6")), Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: from_bvlProg_env_12 = write «bvl_const_delete_var» bvl_const_delete_var_v from_bvlProg_env_11 -/
def from_bvlProg_env_12 : sem_env v :=
  write (implode (lit "bvl_const_delete_var")) bvl_const_delete_var_v from_bvlProg_env_11

/- HOL4: list_oel_3_v =
  Recclosure (merge_env from_bvlProg_env_12 (merge_env from_bviProg_env_21 init_env))
    [(«list_oel_3»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
               (Con (SOME (Short «Some»)) [Var (Short «v2»)])
               (App Opapp
                  [App Opapp [Var (Short «list_oel_3»); App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                   Var (Short «v1»)]))]))] «list_oel_3» -/
def list_oel_3_v : v :=
  Recclosure (merge_env from_bvlProg_env_12 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "list_oel_3"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_oel_3"))),
                          App (Arith ast.Sub IntT)
                            [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "list_oel_3"))

/- HOL4: from_bvlProg_env_13 = write «list_oel_3» list_oel_3_v from_bvlProg_env_12 -/
def from_bvlProg_env_13 : sem_env v := write (implode (lit "list_oel_3")) list_oel_3_v from_bvlProg_env_12

/- HOL4: bvl_const_compile_v =
  Recclosure (merge_env from_bvlProg_env_13 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_const_compile»,«v64»,
      Fun «v65»
        (Mat (Var (Short «v65»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v63»; Pvar «v62»],
             Mat (Var (Short «v62»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v63»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v20»],
                     Mat (App Opapp [App Opapp [Var (Short «list_oel_3»); Var (Short «v20»)]; Var (Short «v64»)])
                       [(Pcon (SOME (Short «None»)) [],
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v20»)];
                            Con (SOME (Short «[]»)) []]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v19»],
                         Mat (Var (Short «v19»))
                           [(Pcon (SOME (Short «None»)) [],
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v20»)];
                                Con (SOME (Short «[]»)) []]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v18»],
                             Mat (Var (Short «v18»))
                               [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Var_1»)))
                                      [App (Arith Add IntT) [Var (Short «v20»); Var (Short «v1»)]];
                                    Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «If_2»)))
                                      [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)];
                                    Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                      [Var (Short «v6»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Raise_2»))) [Var (Short «v7»)];
                                    Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                                      [Var (Short «v9»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Tick_2»))) [Var (Short «v10»)];
                                    Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                      [Var (Short «v13»); Var (Short «v12»); Var (Short «v11»)];
                                    Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v15»); Var (Short «v14»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Op»))) [Var (Short «v17»); Var (Short «v16»)];
                                    Con (SOME (Short «[]»)) []])])])]);
                    (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
                     Let (SOME «v23»)
                       (App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                              Con (SOME (Short «::»)) [Var (Short «v26»); Con (SOME (Short «[]»)) []]]])
                       (Let (SOME «v22»)
                          (App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                                 Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]])
                          (Let (SOME «v21»)
                             (App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                                    Con (SOME (Short «::»)) [Var (Short «v24»); Con (SOME (Short «[]»)) []]]])
                             (If
                                (App Equality
                                   [Var (Short «v23»);
                                    App Opapp
                                      [Var (Short «bvl_bool»);
                                       App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]])
                                (Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []])
                                (If
                                   (App Equality
                                      [Var (Short «v23»);
                                       App Opapp
                                         [Var (Short «bvl_bool»);
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]])
                                   (Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []])
                                   (Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «If_2»)))
                                         [Var (Short «v23»); Var (Short «v22»); Var (Short «v21»)];
                                       Con (SOME (Short «[]»)) []]))))));
                    (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v29»; Pvar «v28»],
                     Let (SOME «v27»)
                       (App Opapp [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)]; Var (Short «v29»)])
                       (Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                             [App Opapp
                                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «bvl_const_delete_var»)];
                                 Var (Short «v27»)];
                              App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp
                                      [Var (Short «bvl_const_compile»);
                                       App ListAppend
                                         [App Opapp [Var (Short «bvl_const_extract_list»); Var (Short «v27»)];
                                          Var (Short «v64»)]];
                                    Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]]]];
                           Con (SOME (Short «[]»)) []]));
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v30»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                          [App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                                 Con (SOME (Short «::»)) [Var (Short «v30»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v32»; Pvar «v31»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                          [App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                                 Con (SOME (Short «::»)) [Var (Short «v32»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp
                                   [Var (Short «bvl_const_compile»);
                                    Con (SOME (Short «::»)) [Con (SOME (Short «None»)) []; Var (Short «v64»)]];
                                 Con (SOME (Short «::»)) [Var (Short «v31»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v33»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                          [App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                                 Con (SOME (Short «::»)) [Var (Short «v33»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v36»; Pvar «v35»; Pvar «v34»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                          [Var (Short «v36»); Var (Short «v35»);
                           App Opapp [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)]; Var (Short «v34»)]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v57»; Pvar «v56»],
                     Mat (App Opapp [App Opapp [Var (Short «list_oel_3»); Var (Short «v56»)]; Var (Short «v64»)])
                       [(Pcon (SOME (Short «None»)) [],
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Force_1»))) [Var (Short «v57»); Var (Short «v56»)];
                            Con (SOME (Short «[]»)) []]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v55»],
                         Mat (Var (Short «v55»))
                           [(Pcon (SOME (Short «None»)) [],
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                  [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v54»],
                             Mat (Var (Short «v54»))
                               [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v37»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); App (Arith Add IntT) [Var (Short «v56»); Var (Short «v37»)]];
                                    Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v40»; Pvar «v39»; Pvar «v38»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v42»; Pvar «v41»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v43»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v45»; Pvar «v44»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v46»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v49»; Pvar «v48»; Pvar «v47»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v51»; Pvar «v50»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []]);
                                (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v53»; Pvar «v52»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                      [Var (Short «v57»); Var (Short «v56»)]; Con (SOME (Short «[]»)) []])])])]);
                    (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v59»; Pvar «v58»],
                     Con (SOME (Short «::»))
                       [App Opapp
                          [App Opapp [Var (Short «bvl_const_smartop»); Var (Short «v59»)];
                           App Opapp [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)]; Var (Short «v58»)]];
                        Con (SOME (Short «[]»)) []])]);
                (Pcon (SOME (Short «::»)) [Pvar «v61»; Pvar «v60»],
                 App ListAppend
                   [App Opapp
                      [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                       Con (SOME (Short «::»)) [Var (Short «v63»); Con (SOME (Short «[]»)) []]];
                    App Opapp
                      [App Opapp [Var (Short «bvl_const_compile»); Var (Short «v64»)];
                       Con (SOME (Short «::»)) [Var (Short «v61»); Var (Short «v60»)]]])])]))] «bvl_const_compile» -/
def bvl_const_compile_v : v :=
  Recclosure (merge_env from_bvlProg_env_13 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_const_compile"), implode (lit "v64"),
        Fun (implode (lit "v65"))
          (Mat (Ident («namespace».Short (implode (lit "v65"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                Mat (Ident («namespace».Short (implode (lit "v62"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v63"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Pvar (implode (lit "v20"))],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "list_oel_3"))),
                                      Ident («namespace».Short (implode (lit "v20")))],
                                  Ident («namespace».Short (implode (lit "v64")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_1")))))
                                        [Ident («namespace».Short (implode (lit "v20")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v19"))],
                                  Mat (Ident («namespace».Short (implode (lit "v19"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_1")))))
                                              [Ident («namespace».Short (implode (lit "v20")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v18"))],
                                        Mat (Ident («namespace».Short (implode (lit "v18"))))
                                          [(Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Pvar (implode (lit "v1"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_1")))))
                                                    [App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v20"))),
                                                          Ident («namespace».Short (implode (lit "v1")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "If_2")))))
                                                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")),
                                                  Pvar (implode (lit "v2"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "If_2")))))
                                                    [Ident («namespace».Short (implode (lit "v4"))),
                                                      Ident («namespace».Short (implode (lit "v3"))),
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Let_1")))))
                                                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Let_1")))))
                                                    [Ident («namespace».Short (implode (lit "v6"))),
                                                      Ident («namespace».Short (implode (lit "v5")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Raise_2")))))
                                                [Pvar (implode (lit "v7"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Raise_2")))))
                                                    [Ident («namespace».Short (implode (lit "v7")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Handle_1")))))
                                                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Handle_1")))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tick_2")))))
                                                [Pvar (implode (lit "v10"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Tick_2")))))
                                                    [Ident («namespace».Short (implode (lit "v10")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Call_2")))))
                                                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
                                                  Pvar (implode (lit "v11"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Call_2")))))
                                                    [Ident («namespace».Short (implode (lit "v13"))),
                                                      Ident («namespace».Short (implode (lit "v12"))),
                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Force_1")))))
                                                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v15"))),
                                                      Ident («namespace».Short (implode (lit "v14")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op")))))
                                                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op")))))
                                                    [Ident («namespace».Short (implode (lit "v17"))),
                                                      Ident («namespace».Short (implode (lit "v16")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_2")))))
                              [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                            Let (some (implode (lit "v23")))
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                          Ident («namespace».Short (implode (lit "v64")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v26"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Let (some (implode (lit "v22")))
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "hd")))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                            Ident («namespace».Short (implode (lit "v64")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v25"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                (Let (some (implode (lit "v21")))
                                  (App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                              Ident («namespace».Short (implode (lit "v64")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v24"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                  (If
                                    (App Equality
                                      [Ident («namespace».Short (implode (lit "v23"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_bool"))),
                                            App (Test (Compare Leq) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v22"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []])
                                    (If
                                      (App Equality
                                        [Ident («namespace».Short (implode (lit "v23"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_bool"))),
                                              App (Test (Compare Lt) IntT)
                                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v21"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []])
                                      (Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "If_2")))))
                                            [Ident («namespace».Short (implode (lit "v23"))),
                                              Ident («namespace».Short (implode (lit "v22"))),
                                              Ident («namespace».Short (implode (lit "v21")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []])))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_1")))))
                              [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                            Let (some (implode (lit "v27")))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                      Ident («namespace».Short (implode (lit "v64")))],
                                  Ident («namespace».Short (implode (lit "v29")))])
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Let_1")))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "bvl_const_delete_var")))],
                                          Ident («namespace».Short (implode (lit "v27")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                                  App ListAppend
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "bvl_const_extract_list"))),
                                                          Ident («namespace».Short (implode (lit "v27")))],
                                                      Ident («namespace».Short (implode (lit "v64")))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v28"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_2")))))
                              [Pvar (implode (lit "v30"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_2")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                                Ident («namespace».Short (implode (lit "v64")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v30"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_1")))))
                              [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Handle_1")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                                Ident («namespace».Short (implode (lit "v64")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v32"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                                    Ident («namespace».Short (implode (lit "v64")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v31"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_2")))))
                              [Pvar (implode (lit "v33"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_2")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                                Ident («namespace».Short (implode (lit "v64")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v33"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_2")))))
                              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Call_2")))))
                                  [Ident («namespace».Short (implode (lit "v36"))),
                                    Ident («namespace».Short (implode (lit "v35"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                            Ident («namespace».Short (implode (lit "v64")))],
                                        Ident («namespace».Short (implode (lit "v34")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_1")))))
                              [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "list_oel_3"))),
                                      Ident («namespace».Short (implode (lit "v56")))],
                                  Ident («namespace».Short (implode (lit "v64")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Force_1")))))
                                        [Ident («namespace».Short (implode (lit "v57"))),
                                          Ident («namespace».Short (implode (lit "v56")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v55"))],
                                  Mat (Ident («namespace».Short (implode (lit "v55"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Force_1")))))
                                              [Ident («namespace».Short (implode (lit "v57"))),
                                                Ident («namespace».Short (implode (lit "v56")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v54"))],
                                        Mat (Ident («namespace».Short (implode (lit "v54"))))
                                          [(Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Var_1")))))
                                                [Pvar (implode (lit "v37"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      App (Arith ast.Add IntT)
                                                        [Ident («namespace».Short (implode (lit "v56"))),
                                                          Ident («namespace».Short (implode (lit "v37")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "If_2")))))
                                                [Pvar (implode (lit "v40")), Pvar (implode (lit "v39")),
                                                  Pvar (implode (lit "v38"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Let_1")))))
                                                [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Raise_2")))))
                                                [Pvar (implode (lit "v43"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Handle_1")))))
                                                [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Tick_2")))))
                                                [Pvar (implode (lit "v46"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Call_2")))))
                                                [Pvar (implode (lit "v49")), Pvar (implode (lit "v48")),
                                                  Pvar (implode (lit "v47"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Force_1")))))
                                                [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op")))))
                                                [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Force_1")))))
                                                    [Ident («namespace».Short (implode (lit "v57"))),
                                                      Ident («namespace».Short (implode (lit "v56")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_const_smartop"))),
                                        Ident («namespace».Short (implode (lit "v59")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                            Ident («namespace».Short (implode (lit "v64")))],
                                        Ident («namespace».Short (implode (lit "v58")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                      App ListAppend
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                  Ident («namespace».Short (implode (lit "v64")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v63"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
                                  Ident («namespace».Short (implode (lit "v64")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v61"))),
                                  Ident («namespace».Short (implode (lit "v60")))]]])])]))]
    (implode (lit "bvl_const_compile"))

/- HOL4: from_bvlProg_env_14 = write «bvl_const_compile» bvl_const_compile_v from_bvlProg_env_13 -/
def from_bvlProg_env_14 : sem_env v :=
  write (implode (lit "bvl_const_compile")) bvl_const_compile_v from_bvlProg_env_13

/- HOL4: bvl_const_compile_exp_v =
  Closure (merge_env from_bvlProg_env_14 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Mat
       (App Opapp
          [App Opapp [Var (Short «bvl_const_compile»); Con (SOME (Short «[]»)) []];
           Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]])
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «explorerProg» (Short «Var_1»))) [Lit (IntLit 0)]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def bvl_const_compile_exp_v : v :=
  Closure (merge_env from_bvlProg_env_14 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Mat
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "bvl_const_compile"))),
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v3"))), Con (some («namespace».Short (implode (lit "[]")))) []]])
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
            [Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_bvlProg_env_15 = write «bvl_const_compile_exp» bvl_const_compile_exp_v from_bvlProg_env_14 -/
def from_bvlProg_env_15 : sem_env v :=
  write (implode (lit "bvl_const_compile_exp")) bvl_const_compile_exp_v from_bvlProg_env_14

/- HOL4: misc_enumerate_v =
  Recclosure (merge_env from_bvlProg_env_15 (merge_env from_bviProg_env_21 init_env))
    [(«misc_enumerate»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [Con NONE [Var (Short «v3»); Var (Short «v2»)];
                App Opapp
                  [App Opapp [Var (Short «misc_enumerate»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                   Var (Short «v1»)]])]))] «misc_enumerate» -/
def misc_enumerate_v : v :=
  Recclosure (merge_env from_bvlProg_env_15 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "misc_enumerate"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "misc_enumerate"))),
                            App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "misc_enumerate"))

/- HOL4: from_bvlProg_env_16 = write «misc_enumerate» misc_enumerate_v from_bvlProg_env_15 -/
def from_bvlProg_env_16 : sem_env v :=
  write (implode (lit "misc_enumerate")) misc_enumerate_v from_bvlProg_env_15

/- HOL4: bvl_handle_smartlet_v =
  Closure (merge_env from_bvlProg_env_16 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v2»)]) (Var (Short «v1»))
          (Con (SOME (Long «explorerProg» (Short «Let_1»))) [Var (Short «v2»); Var (Short «v1»)]))) -/
def bvl_handle_smartlet_v : v :=
  Closure (merge_env from_bvlProg_env_16 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If
        (App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
            Ident («namespace».Short (implode (lit "v2")))])
        (Ident («namespace».Short (implode (lit "v1"))))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
          [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])))

/- HOL4: from_bvlProg_env_17 = write «bvl_handle_smartlet» bvl_handle_smartlet_v from_bvlProg_env_16 -/
def from_bvlProg_env_17 : sem_env v :=
  write (implode (lit "bvl_handle_smartlet")) bvl_handle_smartlet_v from_bvlProg_env_16

/- HOL4: bvl_handle_letlet_v =
  Closure (merge_env from_bvlProg_env_17 (merge_env from_bviProg_env_21 init_env)) «v13»
    (Fun «v14»
       (Fun «v12»
          (Let (SOME «v11»)
             (App Opapp [App Opapp [Var (Long «List» (Short «genlist»)); Var (Short «id»)]; Var (Short «v13»)])
             (Let (SOME «v9»)
                (App Opapp
                   [App Opapp
                      [Var (Long «List» (Short «filter»));
                       Fun «v10»
                         (App Opapp
                            [Var (Long «Option» (Short «isSome»));
                             App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v10»)]; Var (Short «v14»)]])];
                    Var (Short «v11»)])
                (Let (SOME «v5»)
                   (App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          Fun «v8»
                            (Mat (Var (Short «v8»))
                               [(Pcon NONE [Pvar «v7»; Pvar «v6»],Con NONE [Var (Short «v6»); Var (Short «v7»)])])];
                       App Opapp [App Opapp [Var (Short «misc_enumerate»); Lit (IntLit 0)]; Var (Short «v9»)]])
                   (Let (SOME «v2»)
                      (App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «genlist»));
                             Fun «v4»
                               (Mat
                                  (App Opapp
                                     [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v5»)];
                                      Var (Short «v4»)])
                                  [(Pcon (SOME (Short «None»)) [],
                                    Con (SOME (Long «explorerProg» (Short «Op»)))
                                      [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                         [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                       Con (SOME (Short «[]»)) []]);
                                   (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                    Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v3»)])])];
                          Var (Short «v13»)])
                      (Con (SOME (Long «explorerProg» (Short «Let_1»)))
                         [App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «map»));
                                Fun «v1» (Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)])];
                             Var (Short «v9»)];
                          App Opapp [App Opapp [Var (Short «bvl_handle_smartlet»); Var (Short «v2»)]; Var (Short «v12»)]]))))))) -/
def bvl_handle_letlet_v : v :=
  Closure (merge_env from_bvlProg_env_17 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Fun (implode (lit "v12"))
        (Let (some (implode (lit "v11")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                  Ident («namespace».Short (implode (lit "id")))],
              Ident («namespace».Short (implode (lit "v13")))])
          (Let (some (implode (lit "v9")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
                    Fun (implode (lit "v10"))
                      (App Opapp
                        [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "isSome")))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v14")))]])],
                Ident («namespace».Short (implode (lit "v11")))])
            (Let (some (implode (lit "v5")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Fun (implode (lit "v8"))
                        (Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v7")))])])],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "misc_enumerate"))), Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit "v9")))]])
              (Let (some (implode (lit "v2")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                        Fun (implode (lit "v4"))
                          (Mat
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Alist"))
                                        («namespace».Short (implode (lit "lookup")))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                Ident («namespace».Short (implode (lit "v4")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Ident («namespace».Short (implode (lit "v3")))])])],
                    Ident («namespace».Short (implode (lit "v13")))])
                (Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v1"))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v1")))])],
                        Ident («namespace».Short (implode (lit "v9")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_handle_smartlet"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v12")))]])))))))

/- HOL4: from_bvlProg_env_18 = write «bvl_handle_letlet» bvl_handle_letlet_v from_bvlProg_env_17 -/
def from_bvlProg_env_18 : sem_env v :=
  write (implode (lit "bvl_handle_letlet")) bvl_handle_letlet_v from_bvlProg_env_17

/- HOL4: from_bvlProg_env_19 =
  write_cons «Union» (2,TypeStamp «Union» 152 3)
    (write_cons «Shift_2» (2,TypeStamp «Shift_2» 152 2)
       (write_cons «Var_1» (1,TypeStamp «Var_1» 152 1)
          (write_cons «Empty» (0,TypeStamp «Empty» 152 0) from_bvlProg_env_18))) -/
def from_bvlProg_env_19 : sem_env v :=
  write_cons (implode (lit "Union")) (2, TypeStamp (implode (lit "Union")) 152 3)
    (write_cons (implode (lit "Shift_2")) (2, TypeStamp (implode (lit "Shift_2")) 152 2)
      (write_cons (implode (lit "Var_1")) (1, TypeStamp (implode (lit "Var_1")) 152 1)
        (write_cons (implode (lit "Empty")) (0, TypeStamp (implode (lit "Empty")) 152 0) from_bvlProg_env_18)))

/- HOL4: db_vars_db_to_set_acc_v =
  Recclosure (merge_env from_bvlProg_env_19 (merge_env from_bviProg_env_21 init_env))
    [(«db_vars_db_to_set_acc»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «Empty»)) [],Var (Short «v8»));
               (Pcon (SOME (Short «Var_1»)) [Pvar «v1»],
                If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v6»)]) (Var (Short «v8»))
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «sptree_insert_1»); App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v6»)]];
                         Con NONE []]; Var (Short «v8»)]));
               (Pcon (SOME (Short «Shift_2»)) [Pvar «v3»; Pvar «v2»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [Var (Short «db_vars_db_to_set_acc»); App (Arith Add IntT) [Var (Short «v6»); Var (Short «v3»)]];
                      Var (Short «v2»)]; Var (Short «v8»)]);
               (Pcon (SOME (Short «Union»)) [Pvar «v5»; Pvar «v4»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «db_vars_db_to_set_acc»); Var (Short «v6»)]; Var (Short «v5»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «db_vars_db_to_set_acc»); Var (Short «v6»)]; Var (Short «v4»)];
                      Var (Short «v8»)]])])))] «db_vars_db_to_set_acc» -/
def db_vars_db_to_set_acc_v : v :=
  Recclosure (merge_env from_bvlProg_env_19 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "db_vars_db_to_set_acc"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "Empty")))) [],
                  Ident («namespace».Short (implode (lit "v8")))),
                (Pcon (some («namespace».Short (implode (lit "Var_1")))) [Pvar (implode (lit "v1"))],
                  If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v6")))])
                    (Ident («namespace».Short (implode (lit "v8"))))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Ident («namespace».Short (implode (lit "v6")))]],
                            Con none []],
                        Ident («namespace».Short (implode (lit "v8")))])),
                (Pcon (some («namespace».Short (implode (lit "Shift_2"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "db_vars_db_to_set_acc"))),
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v6"))),
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v8")))]),
                (Pcon (some («namespace».Short (implode (lit "Union"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "db_vars_db_to_set_acc"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v5")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "db_vars_db_to_set_acc"))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v8")))]])])))]
    (implode (lit "db_vars_db_to_set_acc"))

/- HOL4: from_bvlProg_env_20 = write «db_vars_db_to_set_acc» db_vars_db_to_set_acc_v from_bvlProg_env_19 -/
def from_bvlProg_env_20 : sem_env v :=
  write (implode (lit "db_vars_db_to_set_acc")) db_vars_db_to_set_acc_v from_bvlProg_env_19

/- HOL4: db_vars_db_to_set_v =
  Closure (merge_env from_bvlProg_env_20 (merge_env from_bviProg_env_21 init_env)) «v1»
    (App Opapp
       [App Opapp [App Opapp [Var (Short «db_vars_db_to_set_acc»); Lit (IntLit 0)]; Var (Short «v1»)];
        Con (SOME (Short «Ln»)) []]) -/
def db_vars_db_to_set_v : v :=
  Closure (merge_env from_bvlProg_env_20 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "db_vars_db_to_set_acc"))), Lit (IntLit (int_of_num 0))],
            Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "Ln")))) []])

/- HOL4: from_bvlProg_env_21 = write «db_vars_db_to_set» db_vars_db_to_set_v from_bvlProg_env_20 -/
def from_bvlProg_env_21 : sem_env v :=
  write (implode (lit "db_vars_db_to_set")) db_vars_db_to_set_v from_bvlProg_env_20

/- HOL4: db_vars_vars_from_list_v =
  Closure (merge_env from_bvlProg_env_21 (merge_env from_bviProg_env_21 init_env)) «v3»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «foldl_1»);
              Fun «v2»
                (Fun «v1» (Con (SOME (Short «Union»)) [Con (SOME (Short «Var_1»)) [Var (Short «v1»)]; Var (Short «v2»)]))];
           Con (SOME (Short «Empty»)) []]; Var (Short «v3»)]) -/
def db_vars_vars_from_list_v : v :=
  Closure (merge_env from_bvlProg_env_21 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "foldl_1"))),
                Fun (implode (lit "v2"))
                  (Fun (implode (lit "v1"))
                    (Con (some («namespace».Short (implode (lit "Union"))))
                      [Con (some («namespace».Short (implode (lit "Var_1"))))
                          [Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v2")))]))],
            Con (some («namespace».Short (implode (lit "Empty")))) []],
        Ident («namespace».Short (implode (lit "v3")))])

/- HOL4: from_bvlProg_env_22 = write «db_vars_vars_from_list» db_vars_vars_from_list_v from_bvlProg_env_21 -/
def from_bvlProg_env_22 : sem_env v :=
  write (implode (lit "db_vars_vars_from_list")) db_vars_vars_from_list_v from_bvlProg_env_21

/- HOL4: bvl_handle_optionalletlet_v =
  Closure (merge_env from_bvlProg_env_22 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v4»
       (Fun «v6»
          (Fun «v8»
             (Fun «v5»
                (Fun «v7»
                   (If (App (Test (Compare Lt) IntT) [Var (Short «v8»); Var (Short «v5»)])
                      (Con NONE
                         [Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []];
                          Con NONE [Var (Short «v6»); Con NONE [Var (Short «v8»); Var (Short «v7»)]]])
                      (Let (SOME «v2») (App Opapp [Var (Short «db_vars_db_to_set»); Var (Short «v6»)])
                         (Let (SOME «v1»)
                            (App Opapp
                               [Var (Short «db_vars_vars_from_list»);
                                App Opapp
                                  [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                   App Opapp [Var (Short «toalist»); Var (Short «v2»)]]])
                            (Con NONE
                               [Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                     [Con (SOME (Short «[]»)) [];
                                      App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «bvl_handle_letlet»); Var (Short «v4»)];
                                            Var (Short «v2»)]; Var (Short «v3»)]]; Con (SOME (Short «[]»)) []];
                                Con NONE [Var (Short «v1»); Con NONE [Lit (IntLit 0); Var (Short «v7»)]]]))))))))) -/
def bvl_handle_optionalletlet_v : v :=
  Closure (merge_env from_bvlProg_env_22 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v8"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v5")))])
                (Con none
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []],
                    Con none
                      [Ident («namespace».Short (implode (lit "v6"))),
                        Con none
                          [Ident («namespace».Short (implode (lit "v8"))),
                            Ident («namespace».Short (implode (lit "v7")))]]])
                (Let (some (implode (lit "v2")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "db_vars_db_to_set"))),
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Let (some (implode (lit "v1")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "db_vars_vars_from_list"))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "toalist"))),
                                Ident («namespace».Short (implode (lit "v2")))]]])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_1")))))
                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_letlet"))),
                                            Ident («namespace».Short (implode (lit "v4")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v3")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con none
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con none
                              [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v7")))]]])))))))))

/- HOL4: from_bvlProg_env_23 = write «bvl_handle_optionalletlet» bvl_handle_optionalletlet_v from_bvlProg_env_22 -/
def from_bvlProg_env_23 : sem_env v :=
  write (implode (lit "bvl_handle_optionalletlet")) bvl_handle_optionalletlet_v from_bvlProg_env_22

/- HOL4: db_vars_mk_union_v =
  Closure (merge_env from_bvlProg_env_23 (merge_env from_bviProg_env_21 init_env)) «v1»
    (Fun «v2»
       (If (App Equality [Var (Short «v1»); Con (SOME (Short «Empty»)) []]) (Var (Short «v2»))
          (If (App Equality [Var (Short «v2»); Con (SOME (Short «Empty»)) []]) (Var (Short «v1»))
             (Con (SOME (Short «Union»)) [Var (Short «v1»); Var (Short «v2»)])))) -/
def db_vars_mk_union_v : v :=
  Closure (merge_env from_bvlProg_env_23 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If
        (App Equality
          [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "Empty")))) []])
        (Ident («namespace».Short (implode (lit "v2"))))
        (If
          (App Equality
            [Ident («namespace».Short (implode (lit "v2"))), Con (some («namespace».Short (implode (lit "Empty")))) []])
          (Ident («namespace».Short (implode (lit "v1"))))
          (Con (some («namespace».Short (implode (lit "Union"))))
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))]))))

/- HOL4: from_bvlProg_env_24 = write «db_vars_mk_union» db_vars_mk_union_v from_bvlProg_env_23 -/
def from_bvlProg_env_24 : sem_env v :=
  write (implode (lit "db_vars_mk_union")) db_vars_mk_union_v from_bvlProg_env_23

/- HOL4: bvl_handle_compile_v =
  Recclosure (merge_env from_bvlProg_env_24 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_compile»,«v114»,
      Fun «v115»
        (Fun «v116»
           (Mat (Var (Short «v116»))
              [(Pcon (SOME (Short «[]»)) [],
                Con NONE
                  [Con (SOME (Short «[]»)) [];
                   Con NONE
                     [Con (SOME (Short «Empty»)) [];
                      Con NONE [Lit (IntLit 0); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]);
               (Pcon (SOME (Short «::»)) [Pvar «v113»; Pvar «v112»],
                Mat (Var (Short «v112»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v113»))
                      [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                        If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v115»)])
                          (Con NONE
                             [Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)];
                                 Con (SOME (Short «[]»)) []];
                              Con NONE
                                [Con (SOME (Short «Var_1»)) [Var (Short «v1»)];
                                 Con NONE
                                   [Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]])
                          (Con NONE
                             [Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Op»)))
                                   [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                      [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                    Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []];
                              Con NONE
                                [Con (SOME (Short «Empty»)) [];
                                 Con NONE
                                   [Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]));
                       (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
                        Let (SOME «v22»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                              Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]])
                          (Mat (Var (Short «v22»))
                             [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                               Mat (Var (Short «v20»))
                                 [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                   Mat (Var (Short «v18»))
                                     [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                       Let (SOME «v15»)
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)];
                                                Var (Short «v115»)];
                                             Con (SOME (Short «::»)) [Var (Short «v24»); Con (SOME (Short «[]»)) []]])
                                         (Mat (Var (Short «v15»))
                                            [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                              Mat (Var (Short «v13»))
                                                [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                                  Mat (Var (Short «v11»))
                                                    [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                                      Let (SOME «v8»)
                                                        (App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «bvl_handle_compile»); Var (Short «v114»)];
                                                               Var (Short «v115»)];
                                                            Con (SOME (Short «::»))
                                                              [Var (Short «v23»); Con (SOME (Short «[]»)) []]])
                                                        (Mat (Var (Short «v8»))
                                                           [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                                             Mat (Var (Short «v6»))
                                                               [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                                                 Mat (Var (Short «v4»))
                                                                   [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                                                     App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [App Opapp
                                                                                [App Opapp
                                                                                   [App Opapp
                                                                                      [Var
                                                                                         (Short
                                                                                            «bvl_handle_optionalletlet»);
                                                                                       Con
                                                                                         (SOME
                                                                                            (Long «explorerProg»
                                                                                               (Short «If_2»)))
                                                                                         [App Opapp
                                                                                            [Var
                                                                                               (Long «List» (Short «hd»));
                                                                                             Var (Short «v21»)];
                                                                                          App Opapp
                                                                                            [Var
                                                                                               (Long «List» (Short «hd»));
                                                                                             Var (Short «v14»)];
                                                                                          App Opapp
                                                                                            [Var
                                                                                               (Long «List» (Short «hd»));
                                                                                             Var (Short «v7»)]]];
                                                                                    Var (Short «v115»)];
                                                                                 App Opapp
                                                                                   [App Opapp
                                                                                      [Var (Short «db_vars_mk_union»);
                                                                                       Var (Short «v19»)];
                                                                                    App Opapp
                                                                                      [App Opapp
                                                                                         [Var (Short «db_vars_mk_union»);
                                                                                          Var (Short «v12»)];
                                                                                       Var (Short «v5»)]]];
                                                                              App (Arith Add IntT)
                                                                                [App (Arith Add IntT)
                                                                                   [App (Arith Add IntT)
                                                                                      [Var (Short «v17»);
                                                                                       Var (Short «v10»)];
                                                                                    Var (Short «v3»)]; Lit (IntLit 1)]];
                                                                           Var (Short «v114»)];
                                                                        Log Andalso
                                                                          (Log Andalso (Var (Short «v16»))
                                                                             (Var (Short «v9»))) (Var (Short «v2»))])])])]))])])]))])])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v42»; Pvar «v41»],
                        If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v42»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                              Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]])
                          (Let (SOME «v40») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v42»)])
                             (Let (SOME «v39»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)];
                                       Var (Short «v115»)]; Var (Short «v42»)])
                                (Mat (Var (Short «v39»))
                                   [(Pcon NONE [Pvar «v38»; Pvar «v37»],
                                     Mat (Var (Short «v37»))
                                       [(Pcon NONE [Pvar «v36»; Pvar «v35»],
                                         Mat (Var (Short «v35»))
                                           [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                             Let (SOME «v32»)
                                               (App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)];
                                                      App (Arith Add IntT) [Var (Short «v115»); Var (Short «v40»)]];
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v41»); Con (SOME (Short «[]»)) []]])
                                               (Mat (Var (Short «v32»))
                                                  [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                                    Mat (Var (Short «v30»))
                                                      [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                                                        Mat (Var (Short «v28»))
                                                          [(Pcon NONE [Pvar «v27»; Pvar «v26»],
                                                            App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [App Opapp
                                                                             [Var (Short «bvl_handle_optionalletlet»);
                                                                              Con
                                                                                (SOME
                                                                                   (Long «explorerProg» (Short «Let_1»)))
                                                                                [Var (Short «v38»);
                                                                                 App Opapp
                                                                                   [Var (Long «List» (Short «hd»));
                                                                                    Var (Short «v31»)]]];
                                                                           Var (Short «v115»)];
                                                                        App Opapp
                                                                          [App Opapp
                                                                             [Var (Short «db_vars_mk_union»);
                                                                              Var (Short «v36»)];
                                                                           Con (SOME (Short «Shift_2»))
                                                                             [Var (Short «v40»); Var (Short «v29»)]]];
                                                                     App (Arith Add IntT)
                                                                       [App (Arith Add IntT)
                                                                          [Var (Short «v34»); Var (Short «v27»)];
                                                                        Lit (IntLit 1)]]; Var (Short «v114»)];
                                                               Log Andalso (Var (Short «v33»)) (Var (Short «v26»))])])])]))])])]))));
                       (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v50»],
                        Let (SOME «v49»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                              Con (SOME (Short «::»)) [Var (Short «v50»); Con (SOME (Short «[]»)) []]])
                          (Mat (Var (Short «v49»))
                             [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                               Mat (Var (Short «v47»))
                                 [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                                   Mat (Var (Short «v45»))
                                     [(Pcon NONE [Pvar «v44»; Pvar «v43»],
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «bvl_handle_optionalletlet»);
                                                         Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                                                           [App Opapp
                                                              [Var (Long «List» (Short «hd»)); Var (Short «v48»)]]];
                                                      Var (Short «v115»)]; Var (Short «v46»)];
                                                App (Arith Add IntT) [Var (Short «v44»); Lit (IntLit 1)]];
                                             Var (Short «v114»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])])])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v66»; Pvar «v65»],
                        Let (SOME «v64»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                              Con (SOME (Short «::»)) [Var (Short «v66»); Con (SOME (Short «[]»)) []]])
                          (Mat (Var (Short «v64»))
                             [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                               Mat (Var (Short «v62»))
                                 [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                                   Mat (Var (Short «v60»))
                                     [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                                       If (Var (Short «v58»))
                                         (Con NONE
                                            [Var (Short «v63»);
                                             Con NONE
                                               [Var (Short «v61»);
                                                Con NONE
                                                  [Var (Short «v59»);
                                                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]])
                                         (Let (SOME «v57»)
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)];
                                                   App (Arith Add IntT) [Var (Short «v115»); Lit (IntLit 1)]];
                                                Con (SOME (Short «::»)) [Var (Short «v65»); Con (SOME (Short «[]»)) []]])
                                            (Mat (Var (Short «v57»))
                                               [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                                                 Mat (Var (Short «v55»))
                                                   [(Pcon NONE [Pvar «v54»; Pvar «v53»],
                                                     Mat (Var (Short «v53»))
                                                       [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                                         Con NONE
                                                           [Con (SOME (Short «::»))
                                                              [Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [Var (Short «bvl_handle_letlet»);
                                                                           Var (Short «v115»)];
                                                                        App Opapp
                                                                          [Var (Short «db_vars_db_to_set»);
                                                                           Var (Short «v61»)]];
                                                                     App Opapp
                                                                       [Var (Long «List» (Short «hd»));
                                                                        Var (Short «v63»)]];
                                                                  App Opapp
                                                                    [Var (Long «List» (Short «hd»)); Var (Short «v56»)]];
                                                               Con (SOME (Short «[]»)) []];
                                                            Con NONE
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [Var (Short «db_vars_mk_union»); Var (Short «v61»)];
                                                                  Con (SOME (Short «Shift_2»))
                                                                    [Lit (IntLit 1); Var (Short «v54»)]];
                                                               Con NONE [Var (Short «v52»); Var (Short «v51»)]]])])])])))])])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v74»],
                        Let (SOME «v73»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                              Con (SOME (Short «::»)) [Var (Short «v74»); Con (SOME (Short «[]»)) []]])
                          (Mat (Var (Short «v73»))
                             [(Pcon NONE [Pvar «v72»; Pvar «v71»],
                               Mat (Var (Short «v71»))
                                 [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                                   Mat (Var (Short «v69»))
                                     [(Pcon NONE [Pvar «v68»; Pvar «v67»],
                                       Con NONE
                                         [Con (SOME (Short «::»))
                                            [Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                                               [App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v72»)]];
                                             Con (SOME (Short «[]»)) []];
                                          Con NONE [Var (Short «v70»); Con NONE [Var (Short «v68»); Var (Short «v67»)]]])])])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v84»; Pvar «v83»; Pvar «v82»],
                        Let (SOME «v81»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                              Var (Short «v82»)])
                          (Mat (Var (Short «v81»))
                             [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                               Mat (Var (Short «v79»))
                                 [(Pcon NONE [Pvar «v78»; Pvar «v77»],
                                   Mat (Var (Short «v77»))
                                     [(Pcon NONE [Pvar «v76»; Pvar «v75»],
                                       App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «bvl_handle_optionalletlet»);
                                                         Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                                           [Var (Short «v84»); Var (Short «v83»); Var (Short «v80»)]];
                                                      Var (Short «v115»)]; Var (Short «v78»)];
                                                App (Arith Add IntT) [Var (Short «v76»); Lit (IntLit 1)]];
                                             Var (Short «v114»)];
                                          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])])])]));
                       (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v86»; Pvar «v85»],
                        If (App (Test (Compare Lt) IntT) [Var (Short «v85»); Var (Short «v115»)])
                          (Con NONE
                             [Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Force_1»)))
                                   [Var (Short «v86»); Var (Short «v85»)]; Con (SOME (Short «[]»)) []];
                              Con NONE
                                [Con (SOME (Short «Var_1»)) [Var (Short «v85»)];
                                 Con NONE
                                   [Lit (IntLit 1); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]])
                          (Con NONE
                             [Con (SOME (Short «::»))
                                [Con (SOME (Long «explorerProg» (Short «Op»)))
                                   [Con (SOME (Long «explorerProg» (Short «Intop»)))
                                      [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                    Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []];
                              Con NONE
                                [Con (SOME (Short «Empty»)) [];
                                 Con NONE
                                   [Lit (IntLit 1); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]]));
                       (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v95»; Pvar «v94»],
                        Let (SOME «v93»)
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                              Var (Short «v94»)])
                          (Mat (Var (Short «v93»))
                             [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                               Mat (Var (Short «v91»))
                                 [(Pcon NONE [Pvar «v90»; Pvar «v89»],
                                   Mat (Var (Short «v89»))
                                     [(Pcon NONE [Pvar «v88»; Pvar «v87»],
                                       If
                                         (App Equality
                                            [Var (Short «v95»);
                                             Con (SOME (Long «explorerProg» (Short «Thunkop»)))
                                               [Con (SOME (Long «Ast» (Short «Forcethunk»))) []]])
                                         (Con NONE
                                            [Con (SOME (Short «::»))
                                               [Con (SOME (Long «explorerProg» (Short «Op»)))
                                                  [Var (Short «v95»); Var (Short «v92»)]; Con (SOME (Short «[]»)) []];
                                             Con NONE
                                               [Var (Short «v90»);
                                                Con NONE
                                                  [App (Arith Add IntT) [Var (Short «v88»); Lit (IntLit 1)];
                                                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]])
                                         (App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «bvl_handle_optionalletlet»);
                                                            Con (SOME (Long «explorerProg» (Short «Op»)))
                                                              [Var (Short «v95»); Var (Short «v92»)]];
                                                         Var (Short «v115»)]; Var (Short «v90»)];
                                                   App (Arith Add IntT) [Var (Short «v88»); Lit (IntLit 1)]];
                                                Var (Short «v114»)]; Var (Short «v87»)]))])])]))]);
                   (Pcon (SOME (Short «::»)) [Pvar «v111»; Pvar «v110»],
                    Let (SOME «v109»)
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)]; Var (Short «v115»)];
                          Con (SOME (Short «::»)) [Var (Short «v113»); Con (SOME (Short «[]»)) []]])
                      (Mat (Var (Short «v109»))
                         [(Pcon NONE [Pvar «v108»; Pvar «v107»],
                           Mat (Var (Short «v107»))
                             [(Pcon NONE [Pvar «v106»; Pvar «v105»],
                               Mat (Var (Short «v105»))
                                 [(Pcon NONE [Pvar «v104»; Pvar «v103»],
                                   Let (SOME «v102»)
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v114»)];
                                            Var (Short «v115»)];
                                         Con (SOME (Short «::»)) [Var (Short «v111»); Var (Short «v110»)]])
                                     (Mat (Var (Short «v102»))
                                        [(Pcon NONE [Pvar «v101»; Pvar «v100»],
                                          Mat (Var (Short «v100»))
                                            [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                                              Mat (Var (Short «v98»))
                                                [(Pcon NONE [Pvar «v97»; Pvar «v96»],
                                                  Con NONE
                                                    [App ListAppend [Var (Short «v108»); Var (Short «v101»)];
                                                     Con NONE
                                                       [App Opapp
                                                          [App Opapp
                                                             [Var (Short «db_vars_mk_union»); Var (Short «v106»)];
                                                           Var (Short «v99»)];
                                                        Con NONE
                                                          [App (Arith Add IntT) [Var (Short «v104»); Var (Short «v97»)];
                                                           Log Andalso (Var (Short «v103»)) (Var (Short «v96»))]]])])])]))])])]))])])))]
    «bvl_handle_compile» -/
def bvl_handle_compile_v : v :=
  Recclosure (merge_env from_bvlProg_env_24 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_compile"), implode (lit "v114"),
        Fun (implode (lit "v115"))
          (Fun (implode (lit "v116"))
            (Mat (Ident («namespace».Short (implode (lit "v116"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Con (some («namespace».Short (implode (lit "Empty")))) [],
                          Con none
                            [Lit (IntLit (int_of_num 0)),
                              App (Test (Compare Leq) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v113")), Pvar (implode (lit "v112"))],
                  Mat (Ident («namespace».Short (implode (lit "v112"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v113"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Pvar (implode (lit "v1"))],
                              If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Ident («namespace».Short (implode (lit "v115")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_1")))))
                                          [Ident («namespace».Short (implode (lit "v1")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Var_1"))))
                                          [Ident («namespace».Short (implode (lit "v1")))],
                                        Con none
                                          [Lit (IntLit (int_of_num 1)),
                                            App (Test (Compare Leq) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Intop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Empty")))) [],
                                        Con none
                                          [Lit (IntLit (int_of_num 1)),
                                            App (Test (Compare Leq) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_2")))))
                                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                              Let (some (implode (lit "v22")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                            Ident («namespace».Short (implode (lit "v114")))],
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v25"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                  [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                      Mat (Ident («namespace».Short (implode (lit "v20"))))
                                        [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                            Mat (Ident («namespace».Short (implode (lit "v18"))))
                                              [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                                  Let (some (implode (lit "v15")))
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvl_handle_compile"))),
                                                                Ident («namespace».Short (implode (lit "v114")))],
                                                            Ident («namespace».Short (implode (lit "v115")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v24"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v12")),
                                                                    Pvar (implode (lit "v11"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v10")),
                                                                          Pvar (implode (lit "v9"))],
                                                                      Let (some (implode (lit "v8")))
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit "bvl_handle_compile"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v114")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v115")))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v23"))),
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []]])
                                                                        (Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v8"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v7")),
                                                                                  Pvar (implode (lit "v6"))],
                                                                              Mat
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v6"))))
                                                                                [(Pcon none
                                                                                      [Pvar (implode (lit "v5")),
                                                                                        Pvar (implode (lit "v4"))],
                                                                                    Mat
                                                                                      (Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v4"))))
                                                                                      [(Pcon none
                                                                                            [Pvar (implode (lit "v3")),
                                                                                              Pvar
                                                                                                (implode (lit "v2"))],
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                                [App Opapp
                                                                                                    [App Opapp
                                                                                                        [App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "bvl_handle_optionalletlet"))),
                                                                                                                  Con
                                                                                                                    (some
                                                                                                                      («namespace».Long
                                                                                                                        (implode
                                                                                                                          (lit
                                                                                                                            "explorerProg"))
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "If_2")))))
                                                                                                                    [App
                                                                                                                        Opapp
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
                                                                                                                                  "v21")))],
                                                                                                                      App
                                                                                                                        Opapp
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
                                                                                                                                  "v14")))],
                                                                                                                      App
                                                                                                                        Opapp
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
                                                                                                                                  "v7")))]]],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v115")))],
                                                                                                          App Opapp
                                                                                                            [App Opapp
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "db_vars_mk_union"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v19")))],
                                                                                                              App Opapp
                                                                                                                [App
                                                                                                                    Opapp
                                                                                                                    [Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "db_vars_mk_union"))),
                                                                                                                      Ident
                                                                                                                        («namespace».Short
                                                                                                                          (implode
                                                                                                                            (lit
                                                                                                                              "v12")))],
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v5")))]]],
                                                                                                      App
                                                                                                        (Arith ast.Add
                                                                                                          IntT)
                                                                                                        [App
                                                                                                            (Arith
                                                                                                              ast.Add
                                                                                                              IntT)
                                                                                                            [App
                                                                                                                (Arith
                                                                                                                  ast.Add
                                                                                                                  IntT)
                                                                                                                [Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v17"))),
                                                                                                                  Ident
                                                                                                                    («namespace».Short
                                                                                                                      (implode
                                                                                                                        (lit
                                                                                                                          "v10")))],
                                                                                                              Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v3")))],
                                                                                                          Lit
                                                                                                            (IntLit
                                                                                                              (int_of_num
                                                                                                                1))]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v114")))],
                                                                                              Log Andalso
                                                                                                (Log Andalso
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v16"))))
                                                                                                  (Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v9")))))
                                                                                                (Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "v2"))))])])])]))])])]))])])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_1")))))
                                [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                              If
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "null")))),
                                    Ident («namespace».Short (implode (lit "v42")))])
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                            Ident («namespace».Short (implode (lit "v114")))],
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v41"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (Let (some (implode (lit "v40")))
                                  (App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v42")))])
                                  (Let (some (implode (lit "v39")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                                Ident («namespace».Short (implode (lit "v114")))],
                                            Ident («namespace».Short (implode (lit "v115")))],
                                        Ident («namespace».Short (implode (lit "v42")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v39"))))
                                      [(Pcon none [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                          Mat (Ident («namespace».Short (implode (lit "v37"))))
                                            [(Pcon none [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                                                Mat (Ident («namespace».Short (implode (lit "v35"))))
                                                  [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                                      Let (some (implode (lit "v32")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "bvl_handle_compile"))),
                                                                    Ident («namespace».Short (implode (lit "v114")))],
                                                                App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v115"))),
                                                                    Ident («namespace».Short (implode (lit "v40")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v41"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]])
                                                        (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v31")),
                                                                  Pvar (implode (lit "v30"))],
                                                              Mat (Ident («namespace».Short (implode (lit "v30"))))
                                                                [(Pcon none
                                                                      [Pvar (implode (lit "v29")),
                                                                        Pvar (implode (lit "v28"))],
                                                                    Mat
                                                                      (Ident («namespace».Short (implode (lit "v28"))))
                                                                      [(Pcon none
                                                                            [Pvar (implode (lit "v27")),
                                                                              Pvar (implode (lit "v26"))],
                                                                          App Opapp
                                                                            [App Opapp
                                                                                [App Opapp
                                                                                    [App Opapp
                                                                                        [App Opapp
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "bvl_handle_optionalletlet"))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Long
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "explorerProg"))
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "Let_1")))))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v38"))),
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
                                                                                                                  "v31")))]]],
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v115")))],
                                                                                          App Opapp
                                                                                            [App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "db_vars_mk_union"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v36")))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Shift_2"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v40"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v29")))]]],
                                                                                      App (Arith ast.Add IntT)
                                                                                        [App (Arith ast.Add IntT)
                                                                                            [Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v34"))),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v27")))],
                                                                                          Lit (IntLit (int_of_num 1))]],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v114")))],
                                                                              Log Andalso
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v33"))))
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode
                                                                                      (lit "v26"))))])])])]))])])])))),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_2")))))
                                [Pvar (implode (lit "v50"))],
                              Let (some (implode (lit "v49")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                            Ident («namespace».Short (implode (lit "v114")))],
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v50"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (Mat (Ident («namespace».Short (implode (lit "v49"))))
                                  [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                      Mat (Ident («namespace».Short (implode (lit "v47"))))
                                        [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                            Mat (Ident («namespace».Short (implode (lit "v45"))))
                                              [(Pcon none [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "bvl_handle_optionalletlet"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Raise_2")))))
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "List"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "hd")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v48")))]]],
                                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                                  Ident («namespace».Short (implode (lit "v46")))],
                                                              App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v44"))),
                                                                  Lit (IntLit (int_of_num 1))]],
                                                          Ident («namespace».Short (implode (lit "v114")))],
                                                      App (Test (Compare Lt) IntT)
                                                        [Lit (IntLit (int_of_num 0)),
                                                          Lit (IntLit (int_of_num 0))]])])])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_1")))))
                                [Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                              Let (some (implode (lit "v64")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                            Ident («namespace».Short (implode (lit "v114")))],
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v66"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (Mat (Ident («namespace».Short (implode (lit "v64"))))
                                  [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                      Mat (Ident («namespace».Short (implode (lit "v62"))))
                                        [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                            Mat (Ident («namespace».Short (implode (lit "v60"))))
                                              [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                                  If (Ident («namespace».Short (implode (lit "v58"))))
                                                    (Con none
                                                      [Ident («namespace».Short (implode (lit "v63"))),
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v61"))),
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v59"))),
                                                                App (Test (Compare Leq) IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Lit (IntLit (int_of_num 0))]]]])
                                                    (Let (some (implode (lit "v57")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode (lit "bvl_handle_compile"))),
                                                                  Ident («namespace».Short (implode (lit "v114")))],
                                                              App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v115"))),
                                                                  Lit (IntLit (int_of_num 1))]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v65"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                      (Mat (Ident («namespace».Short (implode (lit "v57"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v55"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v54")),
                                                                      Pvar (implode (lit "v53"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v53"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v52")),
                                                                            Pvar (implode (lit "v51"))],
                                                                        Con none
                                                                          [Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "explorerProg"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Handle_1")))))
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "bvl_handle_letlet"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v115")))],
                                                                                            App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "db_vars_db_to_set"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v61")))]],
                                                                                        App Opapp
                                                                                          [Ident
                                                                                              («namespace».Long
                                                                                                (implode (lit "List"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "hd")))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "v63")))]],
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "List"))
                                                                                            («namespace».Short
                                                                                              (implode (lit "hd")))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v56")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "[]"))))
                                                                                  []],
                                                                            Con none
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "db_vars_mk_union"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v61")))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "Shift_2"))))
                                                                                      [Lit (IntLit (int_of_num 1)),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v54")))]],
                                                                                Con none
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v52"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "v51")))]]])])])])))])])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_2")))))
                                [Pvar (implode (lit "v74"))],
                              Let (some (implode (lit "v73")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                            Ident («namespace».Short (implode (lit "v114")))],
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v74"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (Mat (Ident («namespace».Short (implode (lit "v73"))))
                                  [(Pcon none [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                      Mat (Ident («namespace».Short (implode (lit "v71"))))
                                        [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                            Mat (Ident («namespace».Short (implode (lit "v69"))))
                                              [(Pcon none [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Tick_2")))))
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v72")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v70"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v68"))),
                                                              Ident
                                                                («namespace».Short (implode (lit "v67")))]]])])])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_2")))))
                                [Pvar (implode (lit "v84")), Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                              Let (some (implode (lit "v81")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                            Ident («namespace».Short (implode (lit "v114")))],
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Ident («namespace».Short (implode (lit "v82")))])
                                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                  [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                      Mat (Ident («namespace».Short (implode (lit "v79"))))
                                        [(Pcon none [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                            Mat (Ident («namespace».Short (implode (lit "v77"))))
                                              [(Pcon none [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                                                  App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit "bvl_handle_optionalletlet"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Call_2")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v84"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v83"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v80")))]],
                                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                                  Ident («namespace».Short (implode (lit "v78")))],
                                                              App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v76"))),
                                                                  Lit (IntLit (int_of_num 1))]],
                                                          Ident («namespace».Short (implode (lit "v114")))],
                                                      App (Test (Compare Lt) IntT)
                                                        [Lit (IntLit (int_of_num 0)),
                                                          Lit (IntLit (int_of_num 0))]])])])])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force_1")))))
                                [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                              If
                                (App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v85"))),
                                    Ident («namespace».Short (implode (lit "v115")))])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Force_1")))))
                                          [Ident («namespace».Short (implode (lit "v86"))),
                                            Ident («namespace».Short (implode (lit "v85")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Var_1"))))
                                          [Ident («namespace».Short (implode (lit "v85")))],
                                        Con none
                                          [Lit (IntLit (int_of_num 1)),
                                            App (Test (Compare Lt) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]])
                                (Con none
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Intop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "Empty")))) [],
                                        Con none
                                          [Lit (IntLit (int_of_num 1)),
                                            App (Test (Compare Leq) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]])),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                              Let (some (implode (lit "v93")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                            Ident («namespace».Short (implode (lit "v114")))],
                                        Ident («namespace».Short (implode (lit "v115")))],
                                    Ident («namespace».Short (implode (lit "v94")))])
                                (Mat (Ident («namespace».Short (implode (lit "v93"))))
                                  [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                                      Mat (Ident («namespace».Short (implode (lit "v91"))))
                                        [(Pcon none [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                                            Mat (Ident («namespace».Short (implode (lit "v89"))))
                                              [(Pcon none [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                                                  If
                                                    (App Equality
                                                      [Ident («namespace».Short (implode (lit "v95"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Thunkop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Forcethunk")))))
                                                              []]])
                                                    (Con none
                                                      [Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Op")))))
                                                              [Ident («namespace».Short (implode (lit "v95"))),
                                                                Ident («namespace».Short (implode (lit "v92")))],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v90"))),
                                                            Con none
                                                              [App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v88"))),
                                                                    Lit (IntLit (int_of_num 1))],
                                                                App (Test (Compare Lt) IntT)
                                                                  [Lit (IntLit (int_of_num 0)),
                                                                    Lit (IntLit (int_of_num 0))]]]])
                                                    (App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode
                                                                                  (lit "bvl_handle_optionalletlet"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Op")))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v95"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v92")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v115")))],
                                                                    Ident («namespace».Short (implode (lit "v90")))],
                                                                App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v88"))),
                                                                    Lit (IntLit (int_of_num 1))]],
                                                            Ident («namespace».Short (implode (lit "v114")))],
                                                        Ident («namespace».Short (implode (lit "v87")))]))])])]))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v111")), Pvar (implode (lit "v110"))],
                        Let (some (implode (lit "v109")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                      Ident («namespace».Short (implode (lit "v114")))],
                                  Ident («namespace».Short (implode (lit "v115")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v113"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (Mat (Ident («namespace».Short (implode (lit "v109"))))
                            [(Pcon none [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                                Mat (Ident («namespace».Short (implode (lit "v107"))))
                                  [(Pcon none [Pvar (implode (lit "v106")), Pvar (implode (lit "v105"))],
                                      Mat (Ident («namespace».Short (implode (lit "v105"))))
                                        [(Pcon none [Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
                                            Let (some (implode (lit "v102")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                                                          Ident («namespace».Short (implode (lit "v114")))],
                                                      Ident («namespace».Short (implode (lit "v115")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v111"))),
                                                      Ident («namespace».Short (implode (lit "v110")))]])
                                              (Mat (Ident («namespace».Short (implode (lit "v102"))))
                                                [(Pcon none [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v100"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v98"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v97")),
                                                                    Pvar (implode (lit "v96"))],
                                                                Con none
                                                                  [App ListAppend
                                                                      [Ident («namespace».Short (implode (lit "v108"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v101")))],
                                                                    Con none
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "db_vars_mk_union"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v106")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v99")))],
                                                                        Con none
                                                                          [App (Arith ast.Add IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v104"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v97")))],
                                                                            Log Andalso
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v103"))))
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit
                                                                                      "v96"))))]]])])])]))])])]))])])))]
    (implode (lit "bvl_handle_compile"))

/- HOL4: from_bvlProg_env_25 = write «bvl_handle_compile» bvl_handle_compile_v from_bvlProg_env_24 -/
def from_bvlProg_env_25 : sem_env v :=
  write (implode (lit "bvl_handle_compile")) bvl_handle_compile_v from_bvlProg_env_24

/- HOL4: bvl_handle_can_raise1_v =
  Recclosure (merge_env from_bvlProg_env_25 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_can_raise»,«v18»,
      Mat (Var (Short «v18»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
          Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v4»)])
            (Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v3»)])
               (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v2»)])));
         (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
          Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v5»)])
            (App Opapp [Var (Short «bvl_handle_can_raise1»); Var (Short «v6»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
          App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v8»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
          App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v10»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
          Log Orelse
            (App Equality
               [Var (Short «v17»);
                Con (SOME (Long «explorerProg» (Short «Thunkop»))) [Con (SOME (Long «Ast» (Short «Forcethunk»))) []]])
            (App Opapp [Var (Short «bvl_handle_can_raise1»); Var (Short «v16»)]))]);
     («bvl_handle_can_raise1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v2»)])
            (App Opapp [Var (Short «bvl_handle_can_raise1»); Var (Short «v1»)]))])] «bvl_handle_can_raise1» -/
def bvl_handle_can_raise1_v : v :=
  Recclosure (merge_env from_bvlProg_env_25 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_can_raise"), implode (lit "v18"),
        Mat (Ident («namespace».Short (implode (lit "v18"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v4")))])
                (Log Orelse
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                      Ident («namespace».Short (implode (lit "v3")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                      Ident («namespace».Short (implode (lit "v2")))]))),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v5")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise1"))),
                    Ident («namespace».Short (implode (lit "v6")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [Pvar (implode (lit "v7"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                  Ident («namespace».Short (implode (lit "v8")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [Pvar (implode (lit "v10"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                  Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Log Orelse
                (App Equality
                  [Ident («namespace».Short (implode (lit "v17"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Forcethunk")))))
                          []]])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise1"))),
                    Ident («namespace».Short (implode (lit "v16")))]))]),
      (implode (lit "bvl_handle_can_raise1"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise1"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "bvl_handle_can_raise1"))

/- HOL4: bvl_handle_can_raise_v =
  Recclosure (merge_env from_bvlProg_env_25 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_can_raise»,«v18»,
      Mat (Var (Short «v18»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
          Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v4»)])
            (Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v3»)])
               (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v2»)])));
         (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
          Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v5»)])
            (App Opapp [Var (Short «bvl_handle_can_raise1»); Var (Short «v6»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
          App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v8»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
          App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v10»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
          Log Orelse
            (App Equality
               [Var (Short «v17»);
                Con (SOME (Long «explorerProg» (Short «Thunkop»))) [Con (SOME (Long «Ast» (Short «Forcethunk»))) []]])
            (App Opapp [Var (Short «bvl_handle_can_raise1»); Var (Short «v16»)]))]);
     («bvl_handle_can_raise1»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Orelse (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v2»)])
            (App Opapp [Var (Short «bvl_handle_can_raise1»); Var (Short «v1»)]))])] «bvl_handle_can_raise» -/
def bvl_handle_can_raise_v : v :=
  Recclosure (merge_env from_bvlProg_env_25 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_can_raise"), implode (lit "v18"),
        Mat (Ident («namespace».Short (implode (lit "v18"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Pvar (implode (lit "v1"))],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v4")))])
                (Log Orelse
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                      Ident («namespace».Short (implode (lit "v3")))])
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                      Ident («namespace».Short (implode (lit "v2")))]))),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v5")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise1"))),
                    Ident («namespace».Short (implode (lit "v6")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [Pvar (implode (lit "v7"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                  Ident («namespace».Short (implode (lit "v8")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [Pvar (implode (lit "v10"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                  Ident («namespace».Short (implode (lit "v10")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Log Orelse
                (App Equality
                  [Ident («namespace».Short (implode (lit "v17"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Forcethunk")))))
                          []]])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise1"))),
                    Ident («namespace».Short (implode (lit "v16")))]))]),
      (implode (lit "bvl_handle_can_raise1"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Orelse
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise1"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "bvl_handle_can_raise"))

/- HOL4: from_bvlProg_env_26 =
  write «bvl_handle_can_raise» bvl_handle_can_raise_v
    (write «bvl_handle_can_raise1» bvl_handle_can_raise1_v from_bvlProg_env_25) -/
def from_bvlProg_env_26 : sem_env v :=
  write (implode (lit "bvl_handle_can_raise")) bvl_handle_can_raise_v
    (write (implode (lit "bvl_handle_can_raise1")) bvl_handle_can_raise1_v from_bvlProg_env_25)

/- HOL4: bvl_handle_dest_handle_raise_v =
  Closure (merge_env from_bvlProg_env_26 (merge_env from_bviProg_env_21 init_env)) «v18»
    (Mat (Var (Short «v18»))
       [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
         If (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v7»)]) (Con (SOME (Short «None»)) [])
           (Con (SOME (Short «Some»)) [Var (Short «v7»)]));
        (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) [])]) -/
def bvl_handle_dest_handle_raise_v : v :=
  Closure (merge_env from_bvlProg_env_26 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v18"))
    (Mat (Ident («namespace».Short (implode (lit "v18"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
            [Pvar (implode (lit "v7"))],
          If
            (App Opapp
              [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                Ident («namespace».Short (implode (lit "v7")))])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v7")))])),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_27 = write «bvl_handle_dest_handle_raise» bvl_handle_dest_handle_raise_v from_bvlProg_env_26 -/
def from_bvlProg_env_27 : sem_env v :=
  write (implode (lit "bvl_handle_dest_handle_raise")) bvl_handle_dest_handle_raise_v from_bvlProg_env_26

/- HOL4: bvl_handle_dest_handle_let_v =
  Closure (merge_env from_bvlProg_env_27 (merge_env from_bviProg_env_21 init_env)) «v18»
    (Mat (Var (Short «v18»))
       [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
         If (App Opapp [Var (Short «bvl_handle_can_raise1»); Var (Short «v6»)]) (Con (SOME (Short «None»)) [])
           (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v6»); Var (Short «v5»)]]));
        (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) [])]) -/
def bvl_handle_dest_handle_let_v : v :=
  Closure (merge_env from_bvlProg_env_27 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v18"))
    (Mat (Ident («namespace».Short (implode (lit "v18"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          If
            (App Opapp
              [Ident («namespace».Short (implode (lit "bvl_handle_can_raise1"))),
                Ident («namespace».Short (implode (lit "v6")))])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (Con (some («namespace».Short (implode (lit "Some"))))
              [Con none
                  [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))]])),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_28 = write «bvl_handle_dest_handle_let» bvl_handle_dest_handle_let_v from_bvlProg_env_27 -/
def from_bvlProg_env_28 : sem_env v :=
  write (implode (lit "bvl_handle_dest_handle_let")) bvl_handle_dest_handle_let_v from_bvlProg_env_27

/- HOL4: bvl_handle_dest_handle_if_v =
  Closure (merge_env from_bvlProg_env_28 (merge_env from_bviProg_env_21 init_env)) «v18»
    (Mat (Var (Short «v18»))
       [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
         If (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v4»)]) (Con (SOME (Short «None»)) [])
           (If (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v3»)])
              (If (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v2»)]) (Con (SOME (Short «None»)) [])
                 (Con (SOME (Short «Some»))
                    [Con (SOME (Short «Inl»))
                       [Con NONE [Var (Short «v4»); Con NONE [Var (Short «v3»); Var (Short «v2»)]]]]))
              (If (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v2»)])
                 (If (App Opapp [Var (Short «bvl_handle_can_raise»); Var (Short «v3»)]) (Con (SOME (Short «None»)) [])
                    (Con (SOME (Short «Some»))
                       [Con (SOME (Short «Inr»))
                          [Con NONE [Var (Short «v4»); Con NONE [Var (Short «v3»); Var (Short «v2»)]]]]))
                 (Con (SOME (Short «None»)) []))));
        (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) [])]) -/
def bvl_handle_dest_handle_if_v : v :=
  Closure (merge_env from_bvlProg_env_28 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v18"))
    (Mat (Ident («namespace».Short (implode (lit "v18"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          If
            (App Opapp
              [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                Ident («namespace».Short (implode (lit "v4")))])
            (Con (some («namespace».Short (implode (lit "None")))) [])
            (If
              (App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                  Ident («namespace».Short (implode (lit "v3")))])
              (If
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (Con (some («namespace».Short (implode (lit "None")))) [])
                (Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Short (implode (lit "Inl"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v2")))]]]]))
              (If
                (App Opapp
                  [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_can_raise"))),
                      Ident («namespace».Short (implode (lit "v3")))])
                  (Con (some («namespace».Short (implode (lit "None")))) [])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Short (implode (lit "Inr"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con none
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2")))]]]]))
                (Con (some («namespace».Short (implode (lit "None")))) [])))),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_29 = write «bvl_handle_dest_handle_if» bvl_handle_dest_handle_if_v from_bvlProg_env_28 -/
def from_bvlProg_env_29 : sem_env v :=
  write (implode (lit "bvl_handle_dest_handle_if")) bvl_handle_dest_handle_if_v from_bvlProg_env_28

/- HOL4: bvl_handle_handle_adj_vars1_v =
  Recclosure (merge_env from_bvlProg_env_29 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_handle_adj_vars»,«v18»,
      Fun «v19»
        (Fun «v20»
           (Mat (Var (Short «v20»))
              [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                Con (SOME (Long «explorerProg» (Short «Var_1»)))
                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v18»)]) (Var (Short «v1»))
                     (App (Arith Add IntT) [Var (Short «v1»); Var (Short «v19»)])]);
               (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Long «explorerProg» (Short «If_2»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v4»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v3»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v2»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
                Con (SOME (Long «explorerProg» (Short «Let_1»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v6»)];
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «bvl_handle_handle_adj_vars»);
                            App (Arith Add IntT)
                              [Var (Short «v18»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                         Var (Short «v19»)]; Var (Short «v5»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
                Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v7»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
                Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v9»)];
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «bvl_handle_handle_adj_vars»);
                            App (Arith Add IntT) [Var (Short «v18»); Lit (IntLit 1)]]; Var (Short «v19»)];
                      Var (Short «v8»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
                Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v10»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Con (SOME (Long «explorerProg» (Short «Call_2»)))
                  [Var (Short «v13»); Var (Short «v12»);
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v11»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Long «explorerProg» (Short «Force_1»)))
                  [Var (Short «v15»);
                   If (App (Test (Compare Lt) IntT) [Var (Short «v14»); Var (Short «v18»)]) (Var (Short «v14»))
                     (App (Arith Add IntT) [Var (Short «v14»); Var (Short «v19»)])]);
               (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Long «explorerProg» (Short «Op»)))
                  [Var (Short «v17»);
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v16»)]])])));
     («bvl_handle_handle_adj_vars1»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])))] «bvl_handle_handle_adj_vars1» -/
def bvl_handle_handle_adj_vars1_v : v :=
  Recclosure (merge_env from_bvlProg_env_29 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_handle_adj_vars"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Fun (implode (lit "v20"))
            (Mat (Ident («namespace».Short (implode (lit "v20"))))
              [(Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                    [Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                    [If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Ident («namespace».Short (implode (lit "v18")))])
                        (Ident («namespace».Short (implode (lit "v1"))))
                        (App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Ident («namespace».Short (implode (lit "v19")))])]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v6")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v18"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v6")))]]],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v5")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                    [Pvar (implode (lit "v7"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v7")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v9")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v18"))), Lit (IntLit (int_of_num 1))]],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v8")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                    [Pvar (implode (lit "v10"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v10")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                    [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v11")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                    [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                    [Ident («namespace».Short (implode (lit "v15"))),
                      If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v14"))),
                            Ident («namespace».Short (implode (lit "v18")))])
                        (Ident («namespace».Short (implode (lit "v14"))))
                        (App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v14"))),
                            Ident («namespace».Short (implode (lit "v19")))])]),
                (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                    [Ident («namespace».Short (implode (lit "v17"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v16")))]])]))),
      (implode (lit "bvl_handle_handle_adj_vars1"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])])))]
    (implode (lit "bvl_handle_handle_adj_vars1"))

/- HOL4: bvl_handle_handle_adj_vars_v =
  Recclosure (merge_env from_bvlProg_env_29 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_handle_adj_vars»,«v18»,
      Fun «v19»
        (Fun «v20»
           (Mat (Var (Short «v20»))
              [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                Con (SOME (Long «explorerProg» (Short «Var_1»)))
                  [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v18»)]) (Var (Short «v1»))
                     (App (Arith Add IntT) [Var (Short «v1»); Var (Short «v19»)])]);
               (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                Con (SOME (Long «explorerProg» (Short «If_2»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v4»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v3»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v2»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
                Con (SOME (Long «explorerProg» (Short «Let_1»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v6»)];
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «bvl_handle_handle_adj_vars»);
                            App (Arith Add IntT)
                              [Var (Short «v18»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]]];
                         Var (Short «v19»)]; Var (Short «v5»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
                Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v7»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
                Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v9»)];
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «bvl_handle_handle_adj_vars»);
                            App (Arith Add IntT) [Var (Short «v18»); Lit (IntLit 1)]]; Var (Short «v19»)];
                      Var (Short «v8»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
                Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v10»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                Con (SOME (Long «explorerProg» (Short «Call_2»)))
                  [Var (Short «v13»); Var (Short «v12»);
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v11»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
                Con (SOME (Long «explorerProg» (Short «Force_1»)))
                  [Var (Short «v15»);
                   If (App (Test (Compare Lt) IntT) [Var (Short «v14»); Var (Short «v18»)]) (Var (Short «v14»))
                     (App (Arith Add IntT) [Var (Short «v14»); Var (Short «v19»)])]);
               (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
                Con (SOME (Long «explorerProg» (Short «Op»)))
                  [Var (Short «v17»);
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v18»)]; Var (Short «v19»)];
                      Var (Short «v16»)]])])));
     («bvl_handle_handle_adj_vars1»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v2»)];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars1»); Var (Short «v3»)]; Var (Short «v4»)];
                      Var (Short «v1»)]])])))] «bvl_handle_handle_adj_vars» -/
def bvl_handle_handle_adj_vars_v : v :=
  Recclosure (merge_env from_bvlProg_env_29 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_handle_adj_vars"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Fun (implode (lit "v20"))
            (Mat (Ident («namespace».Short (implode (lit "v20"))))
              [(Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                    [Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                    [If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Ident («namespace».Short (implode (lit "v18")))])
                        (Ident («namespace».Short (implode (lit "v1"))))
                        (App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Ident («namespace».Short (implode (lit "v19")))])]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v6")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v18"))),
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "length")))),
                                          Ident («namespace».Short (implode (lit "v6")))]]],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v5")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                    [Pvar (implode (lit "v7"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v7")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v9")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v18"))), Lit (IntLit (int_of_num 1))]],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v8")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                    [Pvar (implode (lit "v10"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v10")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                    [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v11")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                    [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                    [Ident («namespace».Short (implode (lit "v15"))),
                      If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v14"))),
                            Ident («namespace».Short (implode (lit "v18")))])
                        (Ident («namespace».Short (implode (lit "v14"))))
                        (App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v14"))),
                            Ident («namespace».Short (implode (lit "v19")))])]),
                (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                    [Ident («namespace».Short (implode (lit "v17"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v18")))],
                              Ident («namespace».Short (implode (lit "v19")))],
                          Ident («namespace».Short (implode (lit "v16")))]])]))),
      (implode (lit "bvl_handle_handle_adj_vars1"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars1"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])])))]
    (implode (lit "bvl_handle_handle_adj_vars"))

/- HOL4: from_bvlProg_env_30 =
  write «bvl_handle_handle_adj_vars» bvl_handle_handle_adj_vars_v
    (write «bvl_handle_handle_adj_vars1» bvl_handle_handle_adj_vars1_v from_bvlProg_env_29) -/
def from_bvlProg_env_30 : sem_env v :=
  write (implode (lit "bvl_handle_handle_adj_vars")) bvl_handle_handle_adj_vars_v
    (write (implode (lit "bvl_handle_handle_adj_vars1")) bvl_handle_handle_adj_vars1_v from_bvlProg_env_29)

/- HOL4: bvl_handle_handle_simp_list_v =
  Recclosure (merge_env from_bvlProg_env_30 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_handle_simp»,«v18»,
      Mat (Var (Short «v18»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
          Con (SOME (Long «explorerProg» (Short «If_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v4»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v3»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v2»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «explorerProg» (Short «Let_1»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v6»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v5»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Raise_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v7»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
          App Opapp
            [App Opapp [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v9»)]; Var (Short «v8»)];
             Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
          Con (SOME (Long «explorerProg» (Short «Tick_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v10»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «explorerProg» (Short «Call_2»)))
            [Var (Short «v13»); Var (Short «v12»);
             App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v11»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
          Con (SOME (Long «explorerProg» (Short «Force_1»))) [Var (Short «v15»); Var (Short «v14»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «Op»)))
            [Var (Short «v17»); App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v16»)]])]);
     («bvl_handle_handle_simp_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v2»)];
             App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v1»)]])]);
     («bvl_handle_make_handle»,«v16»,
      Fun «v17»
        (Fun «v18»
           (Mat (App Opapp [Var (Short «bvl_handle_dest_handle_raise»); Var (Short «v16»)])
              [(Pcon (SOME (Short «None»)) [],
                Mat (App Opapp [Var (Short «bvl_handle_dest_handle_let»); Var (Short «v16»)])
                  [(Pcon (SOME (Short «None»)) [],
                    Mat (App Opapp [Var (Short «bvl_handle_dest_handle_if»); Var (Short «v16»)])
                      [(Pcon (SOME (Short «None»)) [],
                        Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                          [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v16»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Lit (IntLit 1)];
                                 Var (Short «v18»)];
                              App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v17»)]]]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                        Mat (Var (Short «v11»))
                          [(Pcon (SOME (Short «Inl»)) [Pvar «v5»],
                            Mat (Var (Short «v5»))
                              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con (SOME (Long «explorerProg» (Short «If_2»)))
                                      [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v4»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v2»)];
                                             Var (Short «v17»)]; Var (Short «v18»)];
                                       App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v1»)]])])]);
                           (Pcon (SOME (Short «Inr»)) [Pvar «v10»],
                            Mat (Var (Short «v10»))
                              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                Mat (Var (Short «v8»))
                                  [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                    Con (SOME (Long «explorerProg» (Short «If_2»)))
                                      [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v9»)];
                                       App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v7»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v6»)];
                                             Var (Short «v17»)]; Var (Short «v18»)]])])])])]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                    Mat (Var (Short «v14»))
                      [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                        Con (SOME (Long «explorerProg» (Short «Let_1»)))
                          [App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v13»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v12»)]; Var (Short «v17»)];
                              App (Arith Add IntT)
                                [Var (Short «v18»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v13»)]]]])])]);
               (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                Con (SOME (Long «explorerProg» (Short «Let_1»)))
                  [Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Lit (IntLit 1)]; Var (Short «v18»)];
                      App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v17»)]]])])))]
    «bvl_handle_handle_simp_list» -/
def bvl_handle_handle_simp_list_v : v :=
  Recclosure (merge_env from_bvlProg_env_30 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_handle_simp"), implode (lit "v18"),
        Mat (Ident («namespace».Short (implode (lit "v18"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v5")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_handle_make_handle"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Ident («namespace».Short (implode (lit "v8")))],
                  Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [Pvar (implode (lit "v10"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v10")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v11")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v16")))]])]),
      (implode (lit "bvl_handle_handle_simp_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "bvl_handle_make_handle"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Fun (implode (lit "v18"))
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_raise"))),
                  Ident («namespace».Short (implode (lit "v16")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_let"))),
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_if"))),
                              Ident («namespace».Short (implode (lit "v16")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                              Lit (IntLit (int_of_num 1))],
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                          Ident («namespace».Short (implode (lit "v17")))]]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v5"))],
                                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "If_2")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvl_handle_make_handle"))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Ident («namespace».Short (implode (lit "v17")))],
                                                        Ident («namespace».Short (implode (lit "v18")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]])])]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v10"))],
                                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "If_2")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvl_handle_make_handle"))),
                                                                Ident («namespace».Short (implode (lit "v6")))],
                                                            Ident («namespace».Short (implode (lit "v17")))],
                                                        Ident («namespace».Short (implode (lit "v18")))]])])])])]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v14"))],
                        Mat (Ident («namespace».Short (implode (lit "v14"))))
                          [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_handle_make_handle"))),
                                              Ident («namespace».Short (implode (lit "v12")))],
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v13")))]]]])])]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v18")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                              Ident («namespace».Short (implode (lit "v17")))]]])])))]
    (implode (lit "bvl_handle_handle_simp_list"))

/- HOL4: bvl_handle_handle_simp_v =
  Recclosure (merge_env from_bvlProg_env_30 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_handle_simp»,«v18»,
      Mat (Var (Short «v18»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
          Con (SOME (Long «explorerProg» (Short «If_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v4»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v3»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v2»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «explorerProg» (Short «Let_1»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v6»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v5»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Raise_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v7»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
          App Opapp
            [App Opapp [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v9»)]; Var (Short «v8»)];
             Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
          Con (SOME (Long «explorerProg» (Short «Tick_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v10»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «explorerProg» (Short «Call_2»)))
            [Var (Short «v13»); Var (Short «v12»);
             App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v11»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
          Con (SOME (Long «explorerProg» (Short «Force_1»))) [Var (Short «v15»); Var (Short «v14»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «Op»)))
            [Var (Short «v17»); App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v16»)]])]);
     («bvl_handle_handle_simp_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v2»)];
             App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v1»)]])]);
     («bvl_handle_make_handle»,«v16»,
      Fun «v17»
        (Fun «v18»
           (Mat (App Opapp [Var (Short «bvl_handle_dest_handle_raise»); Var (Short «v16»)])
              [(Pcon (SOME (Short «None»)) [],
                Mat (App Opapp [Var (Short «bvl_handle_dest_handle_let»); Var (Short «v16»)])
                  [(Pcon (SOME (Short «None»)) [],
                    Mat (App Opapp [Var (Short «bvl_handle_dest_handle_if»); Var (Short «v16»)])
                      [(Pcon (SOME (Short «None»)) [],
                        Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                          [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v16»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Lit (IntLit 1)];
                                 Var (Short «v18»)];
                              App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v17»)]]]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                        Mat (Var (Short «v11»))
                          [(Pcon (SOME (Short «Inl»)) [Pvar «v5»],
                            Mat (Var (Short «v5»))
                              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con (SOME (Long «explorerProg» (Short «If_2»)))
                                      [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v4»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v2»)];
                                             Var (Short «v17»)]; Var (Short «v18»)];
                                       App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v1»)]])])]);
                           (Pcon (SOME (Short «Inr»)) [Pvar «v10»],
                            Mat (Var (Short «v10»))
                              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                Mat (Var (Short «v8»))
                                  [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                    Con (SOME (Long «explorerProg» (Short «If_2»)))
                                      [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v9»)];
                                       App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v7»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v6»)];
                                             Var (Short «v17»)]; Var (Short «v18»)]])])])])]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                    Mat (Var (Short «v14»))
                      [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                        Con (SOME (Long «explorerProg» (Short «Let_1»)))
                          [App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v13»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v12»)]; Var (Short «v17»)];
                              App (Arith Add IntT)
                                [Var (Short «v18»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v13»)]]]])])]);
               (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                Con (SOME (Long «explorerProg» (Short «Let_1»)))
                  [Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Lit (IntLit 1)]; Var (Short «v18»)];
                      App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v17»)]]])])))]
    «bvl_handle_handle_simp» -/
def bvl_handle_handle_simp_v : v :=
  Recclosure (merge_env from_bvlProg_env_30 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_handle_simp"), implode (lit "v18"),
        Mat (Ident («namespace».Short (implode (lit "v18"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v5")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_handle_make_handle"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Ident («namespace».Short (implode (lit "v8")))],
                  Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [Pvar (implode (lit "v10"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v10")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v11")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v16")))]])]),
      (implode (lit "bvl_handle_handle_simp_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "bvl_handle_make_handle"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Fun (implode (lit "v18"))
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_raise"))),
                  Ident («namespace».Short (implode (lit "v16")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_let"))),
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_if"))),
                              Ident («namespace».Short (implode (lit "v16")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                              Lit (IntLit (int_of_num 1))],
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                          Ident («namespace».Short (implode (lit "v17")))]]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v5"))],
                                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "If_2")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvl_handle_make_handle"))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Ident («namespace».Short (implode (lit "v17")))],
                                                        Ident («namespace».Short (implode (lit "v18")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]])])]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v10"))],
                                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "If_2")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvl_handle_make_handle"))),
                                                                Ident («namespace».Short (implode (lit "v6")))],
                                                            Ident («namespace».Short (implode (lit "v17")))],
                                                        Ident («namespace».Short (implode (lit "v18")))]])])])])]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v14"))],
                        Mat (Ident («namespace».Short (implode (lit "v14"))))
                          [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_handle_make_handle"))),
                                              Ident («namespace».Short (implode (lit "v12")))],
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v13")))]]]])])]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v18")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                              Ident («namespace».Short (implode (lit "v17")))]]])])))]
    (implode (lit "bvl_handle_handle_simp"))

/- HOL4: bvl_handle_make_handle_v =
  Recclosure (merge_env from_bvlProg_env_30 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_handle_simp»,«v18»,
      Mat (Var (Short «v18»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
          Con (SOME (Long «explorerProg» (Short «If_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v4»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v3»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v2»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
          Con (SOME (Long «explorerProg» (Short «Let_1»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v6»)];
             App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v5»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
          Con (SOME (Long «explorerProg» (Short «Raise_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v7»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
          App Opapp
            [App Opapp [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v9»)]; Var (Short «v8»)];
             Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
          Con (SOME (Long «explorerProg» (Short «Tick_2»)))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v10»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «explorerProg» (Short «Call_2»)))
            [Var (Short «v13»); Var (Short «v12»);
             App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v11»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
          Con (SOME (Long «explorerProg» (Short «Force_1»))) [Var (Short «v15»); Var (Short «v14»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «Op»)))
            [Var (Short «v17»); App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v16»)]])]);
     («bvl_handle_handle_simp_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v2»)];
             App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v1»)]])]);
     («bvl_handle_make_handle»,«v16»,
      Fun «v17»
        (Fun «v18»
           (Mat (App Opapp [Var (Short «bvl_handle_dest_handle_raise»); Var (Short «v16»)])
              [(Pcon (SOME (Short «None»)) [],
                Mat (App Opapp [Var (Short «bvl_handle_dest_handle_let»); Var (Short «v16»)])
                  [(Pcon (SOME (Short «None»)) [],
                    Mat (App Opapp [Var (Short «bvl_handle_dest_handle_if»); Var (Short «v16»)])
                      [(Pcon (SOME (Short «None»)) [],
                        Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                          [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v16»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Lit (IntLit 1)];
                                 Var (Short «v18»)];
                              App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v17»)]]]);
                       (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                        Mat (Var (Short «v11»))
                          [(Pcon (SOME (Short «Inl»)) [Pvar «v5»],
                            Mat (Var (Short «v5»))
                              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Con (SOME (Long «explorerProg» (Short «If_2»)))
                                      [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v4»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v2»)];
                                             Var (Short «v17»)]; Var (Short «v18»)];
                                       App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v1»)]])])]);
                           (Pcon (SOME (Short «Inr»)) [Pvar «v10»],
                            Mat (Var (Short «v10»))
                              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                Mat (Var (Short «v8»))
                                  [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                    Con (SOME (Long «explorerProg» (Short «If_2»)))
                                      [App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v9»)];
                                       App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v7»)];
                                       App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v6»)];
                                             Var (Short «v17»)]; Var (Short «v18»)]])])])])]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                    Mat (Var (Short «v14»))
                      [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                        Con (SOME (Long «explorerProg» (Short «Let_1»)))
                          [App Opapp [Var (Short «bvl_handle_handle_simp_list»); Var (Short «v13»)];
                           App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «bvl_handle_make_handle»); Var (Short «v12»)]; Var (Short «v17»)];
                              App (Arith Add IntT)
                                [Var (Short «v18»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v13»)]]]])])]);
               (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                Con (SOME (Long «explorerProg» (Short «Let_1»)))
                  [Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «bvl_handle_handle_adj_vars»); Lit (IntLit 1)]; Var (Short «v18»)];
                      App Opapp [Var (Short «bvl_handle_handle_simp»); Var (Short «v17»)]]])])))]
    «bvl_handle_make_handle» -/
def bvl_handle_make_handle_v : v :=
  Recclosure (merge_env from_bvlProg_env_30 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_handle_simp"), implode (lit "v18"),
        Mat (Ident («namespace».Short (implode (lit "v18"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v5")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [Pvar (implode (lit "v7"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_handle_make_handle"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Ident («namespace».Short (implode (lit "v8")))],
                  Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [Pvar (implode (lit "v10"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v10")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
                [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v11")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
                [Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v16")))]])]),
      (implode (lit "bvl_handle_handle_simp_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "bvl_handle_make_handle"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Fun (implode (lit "v18"))
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_raise"))),
                  Ident («namespace».Short (implode (lit "v16")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Mat
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_let"))),
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Mat
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_handle_dest_handle_if"))),
                              Ident («namespace».Short (implode (lit "v16")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                      Ident («namespace».Short (implode (lit "v16")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                              Lit (IntLit (int_of_num 1))],
                                          Ident («namespace».Short (implode (lit "v18")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                          Ident («namespace».Short (implode (lit "v17")))]]]),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                              Mat (Ident («namespace».Short (implode (lit "v11"))))
                                [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v5"))],
                                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "If_2")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvl_handle_make_handle"))),
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Ident («namespace».Short (implode (lit "v17")))],
                                                        Ident («namespace».Short (implode (lit "v18")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]])])]),
                                  (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v10"))],
                                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                          Mat (Ident («namespace».Short (implode (lit "v8"))))
                                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "If_2")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "bvl_handle_make_handle"))),
                                                                Ident («namespace».Short (implode (lit "v6")))],
                                                            Ident («namespace».Short (implode (lit "v17")))],
                                                        Ident («namespace».Short (implode (lit "v18")))]])])])])]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v14"))],
                        Mat (Ident («namespace».Short (implode (lit "v14"))))
                          [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp_list"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_handle_make_handle"))),
                                              Ident («namespace».Short (implode (lit "v12")))],
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v18"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v13")))]]]])])]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
                    [Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_handle_handle_adj_vars"))),
                                  Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v18")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                              Ident («namespace».Short (implode (lit "v17")))]]])])))]
    (implode (lit "bvl_handle_make_handle"))

/- HOL4: from_bvlProg_env_31 =
  write «bvl_handle_handle_simp» bvl_handle_handle_simp_v
    (write «bvl_handle_handle_simp_list» bvl_handle_handle_simp_list_v
       (write «bvl_handle_make_handle» bvl_handle_make_handle_v from_bvlProg_env_30)) -/
def from_bvlProg_env_31 : sem_env v :=
  write (implode (lit "bvl_handle_handle_simp")) bvl_handle_handle_simp_v
    (write (implode (lit "bvl_handle_handle_simp_list")) bvl_handle_handle_simp_list_v
      (write (implode (lit "bvl_handle_make_handle")) bvl_handle_make_handle_v from_bvlProg_env_30))

/- HOL4: bvl_handle_compile_exp_v =
  Closure (merge_env from_bvlProg_env_31 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (App Opapp
             [Var (Long «List» (Short «hd»));
              App Opapp
                [Var (Short «fst»);
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «bvl_handle_compile»); Var (Short «v2»)]; Var (Short «v1»)];
                    Con (SOME (Short «::»))
                      [App Opapp
                         [Var (Short «bvl_handle_handle_simp»);
                          App Opapp [Var (Short «bvl_const_compile_exp»); Var (Short «v3»)]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def bvl_handle_compile_exp_v : v :=
  Closure (merge_env from_bvlProg_env_31 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
            App Opapp
              [Ident («namespace».Short (implode (lit "fst"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_handle_compile"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v1")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_handle_handle_simp"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_const_compile_exp"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: from_bvlProg_env_32 = write «bvl_handle_compile_exp» bvl_handle_compile_exp_v from_bvlProg_env_31 -/
def from_bvlProg_env_32 : sem_env v :=
  write (implode (lit "bvl_handle_compile_exp")) bvl_handle_compile_exp_v from_bvlProg_env_31

/- HOL4: bvl_mk_tick_v =
  Closure (merge_env from_bvlProg_env_32 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «funpow»); Fun «v1» (Con (SOME (Long «explorerProg» (Short «Tick_2»))) [Var (Short «v1»)])];
              Var (Short «v3»)]; Var (Short «v2»)])) -/
def bvl_mk_tick_v : v :=
  Closure (merge_env from_bvlProg_env_32 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "funpow"))),
                  Fun (implode (lit "v1"))
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
                      [Ident («namespace».Short (implode (lit "v1")))])],
              Ident («namespace».Short (implode (lit "v3")))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: from_bvlProg_env_33 = write «bvl_mk_tick» bvl_mk_tick_v from_bvlProg_env_32 -/
def from_bvlProg_env_33 : sem_env v := write (implode (lit "bvl_mk_tick")) bvl_mk_tick_v from_bvlProg_env_32

/- HOL4: bvl_inline_tick_inline_v =
  Recclosure (merge_env from_bvlProg_env_33 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_inline_tick_inline»,«v26»,
      Fun «v27»
        (Mat (Var (Short «v27»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v25»; Pvar «v24»],
             Mat (Var (Short «v24»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v25»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «If_2»)))
                          [App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                          [App Opapp
                             [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)]; Var (Short «v6»)];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                          [App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                          [App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                          [App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                 Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                     Mat (Var (Short «v16»))
                       [(Pcon (SOME (Short «None»)) [],
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                              [Var (Short «v17»); Var (Short «v16»);
                               App Opapp
                                 [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                  Var (Short «v15»)]]; Con (SOME (Short «[]»)) []]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                         Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v14»)]; Var (Short «v26»)])
                           [(Pcon (SOME (Short «None»)) [],
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                                  [Var (Short «v17»); Var (Short «v16»);
                                   App Opapp
                                     [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                      Var (Short «v15»)]]; Con (SOME (Short «[]»)) []]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v13»],
                             Mat (Var (Short «v13»))
                               [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                                      [App Opapp
                                         [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                                          Var (Short «v15»)];
                                       App Opapp
                                         [App Opapp
                                            [Var (Short «bvl_mk_tick»);
                                             App (Arith Add IntT) [Var (Short «v17»); Lit (IntLit 1)]];
                                          Var (Short «v11»)]]; Con (SOME (Short «[]»)) []])])])]);
                    (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v19»; Pvar «v18»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Force_1»))) [Var (Short «v19»); Var (Short «v18»)];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v21»; Pvar «v20»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Op»)))
                          [Var (Short «v21»);
                           App Opapp
                             [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)]; Var (Short «v20»)]];
                        Con (SOME (Short «[]»)) []])]);
                (Pcon (SOME (Short «::»)) [Pvar «v23»; Pvar «v22»],
                 Con (SOME (Short «::»))
                   [App Opapp
                      [Var (Long «List» (Short «hd»));
                       App Opapp
                         [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                          Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]];
                    App Opapp
                      [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v26»)];
                       Con (SOME (Short «::»)) [Var (Short «v23»); Var (Short «v22»)]]])])]))] «bvl_inline_tick_inline» -/
def bvl_inline_tick_inline_v : v :=
  Recclosure (merge_env from_bvlProg_env_33 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_inline_tick_inline"), implode (lit "v26"),
        Fun (implode (lit "v27"))
          (Mat (Ident («namespace».Short (implode (lit "v27"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                Mat (Ident («namespace».Short (implode (lit "v24"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v25"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_1")))))
                                  [Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_2")))))
                              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_2")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v2"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_1")))))
                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_1")))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_2")))))
                              [Pvar (implode (lit "v7"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_2")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_1")))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Handle_1")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v9"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_2")))))
                              [Pvar (implode (lit "v10"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_2")))))
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_2")))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                            Mat (Ident («namespace».Short (implode (lit "v16"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Call_2")))))
                                        [Ident («namespace».Short (implode (lit "v17"))),
                                          Ident («namespace».Short (implode (lit "v16"))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                  Ident («namespace».Short (implode (lit "v26")))],
                                              Ident («namespace».Short (implode (lit "v15")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v14"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Ident («namespace».Short (implode (lit "v26")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Call_2")))))
                                              [Ident («namespace».Short (implode (lit "v17"))),
                                                Ident («namespace».Short (implode (lit "v16"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                        Ident («namespace».Short (implode (lit "v26")))],
                                                    Ident («namespace».Short (implode (lit "v15")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v13"))],
                                        Mat (Ident («namespace».Short (implode (lit "v13"))))
                                          [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Let_1")))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "bvl_inline_tick_inline"))),
                                                              Ident («namespace».Short (implode (lit "v26")))],
                                                          Ident («namespace».Short (implode (lit "v15")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "bvl_mk_tick"))),
                                                              App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                                  Lit (IntLit (int_of_num 1))]],
                                                          Ident («namespace».Short (implode (lit "v11")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []])])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_1")))))
                              [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Force_1")))))
                                  [Ident («namespace».Short (implode (lit "v19"))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op")))))
                                  [Ident («namespace».Short (implode (lit "v21"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                            Ident («namespace».Short (implode (lit "v26")))],
                                        Ident («namespace».Short (implode (lit "v20")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                      Ident («namespace».Short (implode (lit "v26")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v25"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                  Ident («namespace».Short (implode (lit "v26")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v23"))),
                                  Ident («namespace».Short (implode (lit "v22")))]]])])]))]
    (implode (lit "bvl_inline_tick_inline"))

/- HOL4: from_bvlProg_env_34 = write «bvl_inline_tick_inline» bvl_inline_tick_inline_v from_bvlProg_env_33 -/
def from_bvlProg_env_34 : sem_env v :=
  write (implode (lit "bvl_inline_tick_inline")) bvl_inline_tick_inline_v from_bvlProg_env_33

/- HOL4: bvl_inline_is_small_aux_v =
  Recclosure (merge_env from_bvlProg_env_34 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_inline_is_small_aux»,«v33»,
      Fun «v34»
        (Mat (Var (Short «v34»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v33»));
            (Pcon (SOME (Short «::»)) [Pvar «v32»; Pvar «v31»],
             Mat (Var (Short «v31»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v32»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],Var (Short «v33»));
                    (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v7»; Pvar «v6»; Pvar «v5»],
                     Let (SOME «v4»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v33»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v3»)
                             (App Opapp
                                [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v4»)];
                                 Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]])
                             (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Let (SOME «v2»)
                                   (App Opapp
                                      [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v3»)];
                                       Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]])
                                   (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                      (App Opapp
                                         [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v2»)];
                                          Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]])))))));
                    (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v11»; Pvar «v10»],
                     Let (SOME «v9»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v33»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v8»)
                             (App Opapp
                                [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v9»)]; Var (Short «v11»)])
                             (If (App (Test Equal IntT) [Var (Short «v8»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (App Opapp
                                   [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v8»)];
                                    Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]])))));
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v13»],
                     Let (SOME «v12»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v33»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v12»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (App Opapp
                             [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v12»)];
                              Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]])));
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v17»; Pvar «v16»],
                     Let (SOME «v15»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v33»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v15»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v14»)
                             (App Opapp
                                [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v15»)];
                                 Con (SOME (Short «::»)) [Var (Short «v17»); Con (SOME (Short «[]»)) []]])
                             (If (App (Test Equal IntT) [Var (Short «v14»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (App Opapp
                                   [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v14»)];
                                    Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]])))));
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v18»],
                     App Opapp
                       [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v33»)];
                        Con (SOME (Short «::»)) [Var (Short «v18»); Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                     Let (SOME «v19»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v33»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v19»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (App Opapp
                             [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v19»)]; Var (Short «v20»)])));
                    (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v24»; Pvar «v23»],Var (Short «v33»));
                    (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v27»; Pvar «v26»],
                     Let (SOME «v25»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v33»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v25»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (App Opapp
                             [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v25»)]; Var (Short «v26»)])))]);
                (Pcon (SOME (Short «::»)) [Pvar «v30»; Pvar «v29»],
                 If (App (Test Equal IntT) [Var (Short «v33»); Lit (IntLit 0)]) (Var (Short «v33»))
                   (Let (SOME «v28»)
                      (App Opapp
                         [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v33»)];
                          Con (SOME (Short «::»)) [Var (Short «v32»); Con (SOME (Short «[]»)) []]])
                      (If (App (Test Equal IntT) [Var (Short «v28»); Lit (IntLit 0)]) (Var (Short «v28»))
                         (App Opapp
                            [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v28»)];
                             Con (SOME (Short «::»)) [Var (Short «v30»); Var (Short «v29»)]]))))])]))]
    «bvl_inline_is_small_aux» -/
def bvl_inline_is_small_aux_v : v :=
  Recclosure (merge_env from_bvlProg_env_34 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_inline_is_small_aux"), implode (lit "v33"),
        Fun (implode (lit "v34"))
          (Mat (Ident («namespace».Short (implode (lit "v34"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v33")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                Mat (Ident («namespace».Short (implode (lit "v31"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v32"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Pvar (implode (lit "v1"))],
                            Ident («namespace».Short (implode (lit "v33")))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_2")))))
                              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Let (some (implode (lit "v4")))
                              (Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (Let (some (implode (lit "v3")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (Let (some (implode (lit "v2")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                              Ident («namespace».Short (implode (lit "v3")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v6"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                      (If
                                        (App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0)))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]))))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_1")))))
                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            Let (some (implode (lit "v9")))
                              (Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (Let (some (implode (lit "v8")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                          Ident («namespace».Short (implode (lit "v9")))],
                                      Ident («namespace».Short (implode (lit "v11")))])
                                  (If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v8"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_2")))))
                              [Pvar (implode (lit "v13"))],
                            Let (some (implode (lit "v12")))
                              (Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v13"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_1")))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            Let (some (implode (lit "v15")))
                              (Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (Let (some (implode (lit "v14")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                          Ident («namespace».Short (implode (lit "v15")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v17"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v14"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v16"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_2")))))
                              [Pvar (implode (lit "v18"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                    Ident («namespace».Short (implode (lit "v33")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v18"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_2")))))
                              [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            Let (some (implode (lit "v19")))
                              (Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v19"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                        Ident («namespace».Short (implode (lit "v19")))],
                                    Ident («namespace».Short (implode (lit "v20")))]))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_1")))))
                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                            Ident («namespace».Short (implode (lit "v33")))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                            Let (some (implode (lit "v25")))
                              (Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v25"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Ident («namespace».Short (implode (lit "v26")))])))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                      If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v33"))), Lit (IntLit (int_of_num 0))])
                        (Ident («namespace».Short (implode (lit "v33"))))
                        (Let (some (implode (lit "v28")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                  Ident («namespace».Short (implode (lit "v33")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v32"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v28"))), Lit (IntLit (int_of_num 0))])
                            (Ident («namespace».Short (implode (lit "v28"))))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                                    Ident («namespace».Short (implode (lit "v28")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v30"))),
                                    Ident («namespace».Short (implode (lit "v29")))]]))))])]))]
    (implode (lit "bvl_inline_is_small_aux"))

/- HOL4: from_bvlProg_env_35 = write «bvl_inline_is_small_aux» bvl_inline_is_small_aux_v from_bvlProg_env_34 -/
def from_bvlProg_env_35 : sem_env v :=
  write (implode (lit "bvl_inline_is_small_aux")) bvl_inline_is_small_aux_v from_bvlProg_env_34

/- HOL4: bvl_inline_is_small_v =
  Closure (merge_env from_bvlProg_env_35 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (App (Arith Not BoolT)
          [App (Test Equal IntT)
             [App Opapp
                [App Opapp [Var (Short «bvl_inline_is_small_aux»); Var (Short «v2»)];
                 Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]; Lit (IntLit 0)]])) -/
def bvl_inline_is_small_v : v :=
  Closure (merge_env from_bvlProg_env_35 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App (Arith ast.Not BoolT)
        [App (Test ast.Equal IntT)
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_inline_is_small_aux"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Lit (IntLit (int_of_num 0))]]))

/- HOL4: from_bvlProg_env_36 = write «bvl_inline_is_small» bvl_inline_is_small_v from_bvlProg_env_35 -/
def from_bvlProg_env_36 : sem_env v :=
  write (implode (lit "bvl_inline_is_small")) bvl_inline_is_small_v from_bvlProg_env_35

/- HOL4: bvl_inline_is_rec_v =
  Recclosure (merge_env from_bvlProg_env_36 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_inline_is_rec»,«v22»,
      Fun «v23»
        (Mat (Var (Short «v23»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
             Mat (Var (Short «v20»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v21»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                     If
                       (App Opapp
                          [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                           Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (If
                          (App Opapp
                             [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                              Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]])
                          (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                          (App Opapp
                             [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                              Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])));
                    (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
                     If (App Opapp [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)]; Var (Short «v6»)])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (App Opapp
                          [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                           Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]));
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
                     App Opapp
                       [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                        Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
                     If
                       (App Opapp
                          [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                           Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (App Opapp
                          [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                           Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]));
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
                     App Opapp
                       [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                        Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                     If (App Equality [Var (Short «v12»); Con (SOME (Short «Some»)) [Var (Short «v22»)]])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (App Opapp [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)]; Var (Short «v11»)]));
                    (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
                     App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                    (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
                     App Opapp [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)]; Var (Short «v16»)])]);
                (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                 If
                   (App Opapp
                      [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                       Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]])
                   (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                   (App Opapp
                      [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v22»)];
                       Con (SOME (Short «::»)) [Var (Short «v19»); Var (Short «v18»)]]))])]))] «bvl_inline_is_rec» -/
def bvl_inline_is_rec_v : v :=
  Recclosure (merge_env from_bvlProg_env_36 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_inline_is_rec"), implode (lit "v22"),
        Fun (implode (lit "v23"))
          (Mat (Ident («namespace».Short (implode (lit "v23"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                Mat (Ident («namespace».Short (implode (lit "v20"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v21"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_1")))))
                              [Pvar (implode (lit "v1"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_2")))))
                              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                            If
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (If
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                        Ident («namespace».Short (implode (lit "v22")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v3"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                (App (Test (Compare Leq) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                        Ident («namespace».Short (implode (lit "v22")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_1")))))
                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            If
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Ident («namespace».Short (implode (lit "v6")))])
                              (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_2")))))
                              [Pvar (implode (lit "v7"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                    Ident («namespace».Short (implode (lit "v22")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v7"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_1")))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            If
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v9"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v8"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_2")))))
                              [Pvar (implode (lit "v10"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                    Ident («namespace».Short (implode (lit "v22")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v10"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_2")))))
                              [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                            If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v12"))),
                                  Con (some («namespace».Short (implode (lit "Some"))))
                                    [Ident («namespace».Short (implode (lit "v22")))]])
                              (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  Ident («namespace».Short (implode (lit "v11")))])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Force_1")))))
                              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op")))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                    Ident («namespace».Short (implode (lit "v22")))],
                                Ident («namespace».Short (implode (lit "v16")))])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                      If
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v21"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]])
                        (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v19"))),
                                Ident («namespace».Short (implode (lit "v18")))]]))])]))]
    (implode (lit "bvl_inline_is_rec"))

/- HOL4: from_bvlProg_env_37 = write «bvl_inline_is_rec» bvl_inline_is_rec_v from_bvlProg_env_36 -/
def from_bvlProg_env_37 : sem_env v :=
  write (implode (lit "bvl_inline_is_rec")) bvl_inline_is_rec_v from_bvlProg_env_36

/- HOL4: bvl_inline_must_inline_v =
  Closure (merge_env from_bvlProg_env_37 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Fun «v2»
       (Fun «v1»
          (If (App Opapp [App Opapp [Var (Short «bvl_inline_is_small»); Var (Short «v2»)]; Var (Short «v1»)])
             (App (Arith Not BoolT)
                [App Opapp
                   [App Opapp [Var (Short «bvl_inline_is_rec»); Var (Short «v3»)];
                    Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]])
             (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])))) -/
def bvl_inline_must_inline_v : v :=
  Closure (merge_env from_bvlProg_env_37 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (If
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bvl_inline_is_small"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v1")))])
          (App (Arith ast.Not BoolT)
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bvl_inline_is_rec"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]))))

/- HOL4: from_bvlProg_env_38 = write «bvl_inline_must_inline» bvl_inline_must_inline_v from_bvlProg_env_37 -/
def from_bvlProg_env_38 : sem_env v :=
  write (implode (lit "bvl_inline_must_inline")) bvl_inline_must_inline_v from_bvlProg_env_37

/- HOL4: bvl_inline_tick_inline_all_v =
  Recclosure (merge_env from_bvlProg_env_38 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_inline_tick_inline_all»,«v11»,
      Fun «v12»
        (Fun «v13»
           (Fun «v14»
              (Mat (Var (Short «v13»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE [Var (Short «v12»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v14»)]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                   Mat (Var (Short «v10»))
                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                       Mat (Var (Short «v7»))
                         [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                           Mat (Var (Short «v5»))
                             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                               Let (SOME «v2»)
                                 (App Opapp
                                    [Var (Long «List» (Short «hd»));
                                     App Opapp
                                       [App Opapp [Var (Short «bvl_inline_tick_inline»); Var (Short «v12»)];
                                        Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]])
                                 (Let (SOME «v1»)
                                    (If
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «bvl_inline_must_inline»); Var (Short «v8»)];
                                              Var (Short «v11»)]; Var (Short «v2»)])
                                       (App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v8»)];
                                              Con NONE [Var (Short «v6»); Var (Short «v2»)]]; Var (Short «v12»)])
                                       (Var (Short «v12»)))
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «bvl_inline_tick_inline_all»); Var (Short «v11»)];
                                              Var (Short «v1»)]; Var (Short «v9»)];
                                        Con (SOME (Short «::»))
                                          [Con NONE
                                             [Var (Short «v8»);
                                              Con NONE [Var (Short «v6»); Con NONE [Var (Short «v2»); Var (Short «v3»)]]];
                                           Var (Short «v14»)]])))])])])]))))] «bvl_inline_tick_inline_all» -/
def bvl_inline_tick_inline_all_v : v :=
  Recclosure (merge_env from_bvlProg_env_38 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_inline_tick_inline_all"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v13"))
            (Fun (implode (lit "v14"))
              (Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "v12"))),
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            Ident («namespace».Short (implode (lit "v14")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                Mat (Ident («namespace».Short (implode (lit "v5"))))
                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                      Let (some (implode (lit "v2")))
                                        (App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "hd")))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline"))),
                                                    Ident («namespace».Short (implode (lit "v12")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                        (Let (some (implode (lit "v1")))
                                          (If
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "bvl_inline_must_inline"))),
                                                        Ident («namespace».Short (implode (lit "v8")))],
                                                    Ident («namespace».Short (implode (lit "v11")))],
                                                Ident («namespace».Short (implode (lit "v2")))])
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                        Ident («namespace».Short (implode (lit "v8")))],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v2")))]],
                                                Ident («namespace».Short (implode (lit "v12")))])
                                            (Ident («namespace».Short (implode (lit "v12")))))
                                          (App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "bvl_inline_tick_inline_all"))),
                                                          Ident («namespace».Short (implode (lit "v11")))],
                                                      Ident («namespace».Short (implode (lit "v1")))],
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con none
                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v2"))),
                                                              Ident («namespace».Short (implode (lit "v3")))]]],
                                                  Ident («namespace».Short (implode (lit "v14")))]])))])])])]))))]
    (implode (lit "bvl_inline_tick_inline_all"))

/- HOL4: from_bvlProg_env_39 = write «bvl_inline_tick_inline_all» bvl_inline_tick_inline_all_v from_bvlProg_env_38 -/
def from_bvlProg_env_39 : sem_env v :=
  write (implode (lit "bvl_inline_tick_inline_all")) bvl_inline_tick_inline_all_v from_bvlProg_env_38

/- HOL4: bvl_inline_var_list_v =
  Recclosure (merge_env from_bvlProg_env_39 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_inline_var_list»,«v26»,
      Fun «v27»
        (Fun «v28»
           (Mat (Con NONE [Var (Short «v27»); Var (Short «v28»)])
              [(Pcon NONE [Pvar «v25»; Pvar «v24»],
                Mat (Var (Short «v25»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v24»))
                      [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v23»; Pvar «v22»],
                    Mat (Var (Short «v23»))
                      [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v5»],
                        Mat (Var (Short «v24»))
                          [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                            Log Andalso (App (Test Equal IntT) [Var (Short «v5»); Var (Short «v26»)])
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «bvl_inline_var_list»);
                                        App (Arith Add IntT) [Var (Short «v26»); Lit (IntLit 1)]]; Var (Short «v22»)];
                                  Var (Short «v3»)]))]);
                       (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v10»; Pvar «v9»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v11»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v13»; Pvar «v12»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v14»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v19»; Pvar «v18»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                       (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v21»; Pvar «v20»],
                        App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])])])))] «bvl_inline_var_list» -/
def bvl_inline_var_list_v : v :=
  Recclosure (merge_env from_bvlProg_env_39 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_inline_var_list"), implode (lit "v26"),
        Fun (implode (lit "v27"))
          (Fun (implode (lit "v28"))
            (Mat
              (Con none
                [Ident («namespace».Short (implode (lit "v27"))), Ident («namespace».Short (implode (lit "v28")))])
              [(Pcon none [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                  Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v24"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Pvar (implode (lit "v5"))],
                              Mat (Ident («namespace».Short (implode (lit "v24"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Log Andalso
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v26")))])
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "bvl_inline_var_list"))),
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v26"))),
                                                      Lit (IntLit (int_of_num 1))]],
                                              Ident («namespace».Short (implode (lit "v22")))],
                                          Ident («namespace».Short (implode (lit "v3")))]))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_2")))))
                                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_1")))))
                                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_2")))))
                                [Pvar (implode (lit "v11"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_1")))))
                                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_2")))))
                                [Pvar (implode (lit "v14"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_2")))))
                                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force_1")))))
                                [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                              App (Test (Compare Lt) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])])])))]
    (implode (lit "bvl_inline_var_list"))

/- HOL4: from_bvlProg_env_40 = write «bvl_inline_var_list» bvl_inline_var_list_v from_bvlProg_env_39 -/
def from_bvlProg_env_40 : sem_env v :=
  write (implode (lit "bvl_inline_var_list")) bvl_inline_var_list_v from_bvlProg_env_39

/- HOL4: bvl_inline_dest_op_v =
  Closure (merge_env from_bvlProg_env_40 (merge_env from_bviProg_env_21 init_env)) «v18»
    (Fun «v19»
       (Mat (Var (Short «v18»))
          [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
            Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
            If
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «bvl_inline_var_list»); Lit (IntLit 0)]; Var (Short «v16»)];
                  Var (Short «v19»)]) (Con (SOME (Short «Some»)) [Var (Short «v17»)]) (Con (SOME (Short «None»)) []))])) -/
def bvl_inline_dest_op_v : v :=
  Closure (merge_env from_bvlProg_env_40 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v18"))
    (Fun (implode (lit "v19"))
      (Mat (Ident («namespace».Short (implode (lit "v18"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
              [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_2")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_2")))))
              [Pvar (implode (lit "v7"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_1")))))
              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_2")))))
              [Pvar (implode (lit "v10"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_2")))))
              [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_1")))))
              [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
            If
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_inline_var_list"))), Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit "v16")))],
                  Ident («namespace».Short (implode (lit "v19")))])
              (Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v17")))])
              (Con (some («namespace».Short (implode (lit "None")))) []))]))

/- HOL4: from_bvlProg_env_41 = write «bvl_inline_dest_op» bvl_inline_dest_op_v from_bvlProg_env_40 -/
def from_bvlProg_env_41 : sem_env v :=
  write (implode (lit "bvl_inline_dest_op")) bvl_inline_dest_op_v from_bvlProg_env_40

/- HOL4: bvl_inline_let_op_v =
  Recclosure (merge_env from_bvlProg_env_41 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_inline_let_op»,«v25»,
      Mat (Var (Short «v25»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v24»; Pvar «v23»],
          Mat (Var (Short «v23»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v24»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «If_2»)))
                       [App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v9»; Pvar «v8»],
                  Let (SOME «v7») (App Opapp [Var (Short «bvl_inline_let_op»); Var (Short «v9»)])
                    (Let (SOME «v6»)
                       (App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]])
                       (Mat
                          (App Opapp [App Opapp [Var (Short «bvl_inline_dest_op»); Var (Short «v6»)]; Var (Short «v7»)])
                          [(Pcon (SOME (Short «None»)) [],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Let_1»))) [Var (Short «v7»); Var (Short «v6»)];
                               Con (SOME (Short «[]»)) []]);
                           (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op»))) [Var (Short «v5»); Var (Short «v7»)];
                               Con (SOME (Short «[]»)) []])])));
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v10»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                       [App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v12»; Pvar «v11»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                       [App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v11»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v13»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Tick_2»)))
                       [App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_let_op»);
                              Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v16»; Pvar «v15»; Pvar «v14»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                       [Var (Short «v16»); Var (Short «v15»);
                        App Opapp [Var (Short «bvl_inline_let_op»); Var (Short «v14»)]]; Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v18»; Pvar «v17»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Force_1»))) [Var (Short «v18»); Var (Short «v17»)];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v20»; Pvar «v19»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Op»)))
                       [Var (Short «v20»); App Opapp [Var (Short «bvl_inline_let_op»); Var (Short «v19»)]];
                     Con (SOME (Short «[]»)) []])]);
             (Pcon (SOME (Short «::»)) [Pvar «v22»; Pvar «v21»],
              Con (SOME (Short «::»))
                [App Opapp
                   [Var (Long «List» (Short «hd»));
                    App Opapp
                      [Var (Short «bvl_inline_let_op»);
                       Con (SOME (Short «::»)) [Var (Short «v24»); Con (SOME (Short «[]»)) []]]];
                 App Opapp
                   [Var (Short «bvl_inline_let_op»); Con (SOME (Short «::»)) [Var (Short «v22»); Var (Short «v21»)]]])])])]
    «bvl_inline_let_op» -/
def bvl_inline_let_op_v : v :=
  Recclosure (merge_env from_bvlProg_env_41 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_inline_let_op"), implode (lit "v25"),
        Mat (Ident («namespace».Short (implode (lit "v25"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              Mat (Ident («namespace».Short (implode (lit "v23"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v24"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_2")))))
                            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_2")))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_1")))))
                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Let (some (implode (lit "v7")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                Ident («namespace».Short (implode (lit "v9")))])
                            (Let (some (implode (lit "v6")))
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v8"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]])
                              (Mat
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_inline_dest_op"))),
                                        Ident («namespace».Short (implode (lit "v6")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let_1")))))
                                          [Ident («namespace».Short (implode (lit "v7"))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op")))))
                                          [Ident («namespace».Short (implode (lit "v5"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []])]))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_2")))))
                            [Pvar (implode (lit "v10"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_2")))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_1")))))
                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_1")))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v12"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v11"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_2")))))
                            [Pvar (implode (lit "v13"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tick_2")))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v13"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_2")))))
                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_2")))))
                                [Ident («namespace».Short (implode (lit "v16"))),
                                  Ident («namespace».Short (implode (lit "v15"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                      Ident («namespace».Short (implode (lit "v14")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Force_1")))))
                            [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force_1")))))
                                [Ident («namespace».Short (implode (lit "v18"))),
                                  Ident («namespace».Short (implode (lit "v17")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Ident («namespace».Short (implode (lit "v20"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                      Ident («namespace».Short (implode (lit "v19")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v24"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v22"))),
                                Ident («namespace».Short (implode (lit "v21")))]]])])])]
    (implode (lit "bvl_inline_let_op"))

/- HOL4: from_bvlProg_env_42 = write «bvl_inline_let_op» bvl_inline_let_op_v from_bvlProg_env_41 -/
def from_bvlProg_env_42 : sem_env v :=
  write (implode (lit "bvl_inline_let_op")) bvl_inline_let_op_v from_bvlProg_env_41

/- HOL4: bvl_inline_remove_ticks_v =
  Recclosure (merge_env from_bvlProg_env_42 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_inline_remove_ticks»,«v22»,
      Mat (Var (Short «v22»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
          Mat (Var (Short «v20»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v21»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Var_1»))) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_2»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «If_2»)))
                       [App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Let_1»))) [Pvar «v6»; Pvar «v5»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Let_1»)))
                       [App Opapp [Var (Short «bvl_inline_remove_ticks»); Var (Short «v6»)];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_2»))) [Pvar «v7»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Raise_2»)))
                       [App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_1»))) [Pvar «v9»; Pvar «v8»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Handle_1»)))
                       [App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]];
                        App Opapp
                          [Var (Long «List» (Short «hd»));
                           App Opapp
                             [Var (Short «bvl_inline_remove_ticks»);
                              Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]]]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_2»))) [Pvar «v10»],
                  App Opapp
                    [Var (Short «bvl_inline_remove_ticks»);
                     Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Call_2»))) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Call_2»)))
                       [Lit (IntLit 0); Var (Short «v12»);
                        App Opapp [Var (Short «bvl_inline_remove_ticks»); Var (Short «v11»)]];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Force_1»))) [Pvar «v15»; Pvar «v14»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Force_1»))) [Var (Short «v15»); Var (Short «v14»)];
                     Con (SOME (Short «[]»)) []]);
                 (Pcon (SOME (Long «explorerProg» (Short «Op»))) [Pvar «v17»; Pvar «v16»],
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «explorerProg» (Short «Op»)))
                       [Var (Short «v17»); App Opapp [Var (Short «bvl_inline_remove_ticks»); Var (Short «v16»)]];
                     Con (SOME (Short «[]»)) []])]);
             (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
              Con (SOME (Short «::»))
                [App Opapp
                   [Var (Long «List» (Short «hd»));
                    App Opapp
                      [Var (Short «bvl_inline_remove_ticks»);
                       Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]]];
                 App Opapp
                   [Var (Short «bvl_inline_remove_ticks»);
                    Con (SOME (Short «::»)) [Var (Short «v19»); Var (Short «v18»)]]])])])] «bvl_inline_remove_ticks» -/
def bvl_inline_remove_ticks_v : v :=
  Recclosure (merge_env from_bvlProg_env_42 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_inline_remove_ticks"), implode (lit "v22"),
        Mat (Ident («namespace».Short (implode (lit "v22"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
              Mat (Ident («namespace».Short (implode (lit "v20"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v21"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_1")))))
                            [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_2")))))
                            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "If_2")))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_1")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_2")))))
                            [Pvar (implode (lit "v7"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Raise_2")))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_1")))))
                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Handle_1")))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v9"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "hd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v8"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_2")))))
                            [Pvar (implode (lit "v10"))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v10"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_2")))))
                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Call_2")))))
                                [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v12"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                      Ident («namespace».Short (implode (lit "v11")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Force_1")))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Force_1")))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op")))))
                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op")))))
                                [Ident («namespace».Short (implode (lit "v17"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                      Ident («namespace».Short (implode (lit "v16")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v21"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v19"))),
                                Ident («namespace».Short (implode (lit "v18")))]]])])])]
    (implode (lit "bvl_inline_remove_ticks"))

/- HOL4: from_bvlProg_env_43 = write «bvl_inline_remove_ticks» bvl_inline_remove_ticks_v from_bvlProg_env_42 -/
def from_bvlProg_env_43 : sem_env v :=
  write (implode (lit "bvl_inline_remove_ticks")) bvl_inline_remove_ticks_v from_bvlProg_env_42

/- HOL4: bvl_inline_tick_compile_prog_v =
  Closure (merge_env from_bvlProg_env_43 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (App Opapp
             [App Opapp
                [App Opapp [App Opapp [Var (Short «bvl_inline_tick_inline_all»); Var (Short «v2»)]; Var (Short «v1»)];
                 Var (Short «v3»)]; Con (SOME (Short «[]»)) []]))) -/
def bvl_inline_tick_compile_prog_v : v :=
  Closure (merge_env from_bvlProg_env_43 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bvl_inline_tick_inline_all"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v3")))],
            Con (some («namespace».Short (implode (lit "[]")))) []])))

/- HOL4: from_bvlProg_env_44 = write «bvl_inline_tick_compile_prog» bvl_inline_tick_compile_prog_v from_bvlProg_env_43 -/
def from_bvlProg_env_44 : sem_env v :=
  write (implode (lit "bvl_inline_tick_compile_prog")) bvl_inline_tick_compile_prog_v from_bvlProg_env_43

/- HOL4: bvl_handle_dest_seq_v =
  Closure (merge_env from_bvlProg_env_44 (merge_env from_bviProg_env_21 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Let_1»)))
           [Pcon (SOME (Short «::»)) [Pvar «v8»; Pcon (SOME (Short «::»)) [Pvar «v7»; Pcon (SOME (Short «[]»)) []]];
            Pcon (SOME (Long «explorerProg» (Short «Var_1»))) [Plit (IntLit 1)]],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v8»); Var (Short «v7»)]]);
        (Pvar «v12»,Con (SOME (Short «None»)) [])]) -/
def bvl_handle_dest_seq_v : v :=
  Closure (merge_env from_bvlProg_env_44 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_1")))))
            [Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v8")),
                  Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pcon (some («namespace».Short (implode (lit "[]")))) []]],
              Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_1")))))
                [Plit (IntLit (int_of_num 1))]],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))]]),
        (Pvar (implode (lit "v12")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_bvlProg_env_45 = write «bvl_handle_dest_seq» bvl_handle_dest_seq_v from_bvlProg_env_44 -/
def from_bvlProg_env_45 : sem_env v :=
  write (implode (lit "bvl_handle_dest_seq")) bvl_handle_dest_seq_v from_bvlProg_env_44

/- HOL4: bvl_handle_compile_seqs_v =
  Recclosure (merge_env from_bvlProg_env_45 (merge_env from_bviProg_env_21 init_env))
    [(«bvl_handle_compile_seqs»,«v7»,
      Fun «v8»
        (Fun «v6»
           (Mat (App Opapp [Var (Short «bvl_handle_dest_seq»); Var (Short «v8»)])
              [(Pcon (SOME (Short «None»)) [],
                Let (SOME «v2»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «bvl_handle_compile_exp»); Var (Short «v7»)]; Lit (IntLit 0)];
                      Var (Short «v8»)])
                  (Mat (Var (Short «v6»))
                     [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
                      (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                       Con (SOME (Long «explorerProg» (Short «Let_1»)))
                         [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []];
                          Con (SOME (Long «explorerProg» (Short «Let_1»)))
                            [Con (SOME (Short «[]»)) [];
                             Con (SOME (Long «explorerProg» (Short «Let_1»)))
                               [Con (SOME (Short «[]»)) []; Var (Short «v1»)]]])]));
               (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «bvl_handle_compile_seqs»); Var (Short «v7»)]; Var (Short «v4»)];
                       Con (SOME (Short «Some»))
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «bvl_handle_compile_seqs»); Var (Short «v7»)]; Var (Short «v3»)];
                             Var (Short «v6»)]]])])])))] «bvl_handle_compile_seqs» -/
def bvl_handle_compile_seqs_v : v :=
  Recclosure (merge_env from_bvlProg_env_45 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvl_handle_compile_seqs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v6"))
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "bvl_handle_dest_seq"))),
                  Ident («namespace».Short (implode (lit "v8")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Let (some (implode (lit "v2")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bvl_handle_compile_exp"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v8")))])
                    (Mat (Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Ident («namespace».Short (implode (lit "v2")))),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_1")))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_1")))))
                                [Con (some («namespace».Short (implode (lit "[]")))) [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Let_1")))))
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Ident («namespace».Short (implode (lit "v1")))]]])])),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bvl_handle_compile_seqs"))),
                                    Ident («namespace».Short (implode (lit "v7")))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "bvl_handle_compile_seqs"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v6")))]]])])])))]
    (implode (lit "bvl_handle_compile_seqs"))

/- HOL4: from_bvlProg_env_46 = write «bvl_handle_compile_seqs» bvl_handle_compile_seqs_v from_bvlProg_env_45 -/
def from_bvlProg_env_46 : sem_env v :=
  write (implode (lit "bvl_handle_compile_seqs")) bvl_handle_compile_seqs_v from_bvlProg_env_45

/- HOL4: bvl_handle_compile_any_v =
  Closure (merge_env from_bvlProg_env_46 (merge_env from_bviProg_env_21 init_env)) «v4»
    (Fun «v2»
       (Fun «v1»
          (Fun «v3»
             (If (Log Andalso (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Var (Short «v4»)))
                (App Opapp
                   [App Opapp [App Opapp [Var (Short «bvl_handle_compile_seqs»); Var (Short «v2»)]; Var (Short «v3»)];
                    Con (SOME (Short «None»)) []])
                (App Opapp
                   [App Opapp [App Opapp [Var (Short «bvl_handle_compile_exp»); Var (Short «v2»)]; Var (Short «v1»)];
                    Var (Short «v3»)]))))) -/
def bvl_handle_compile_any_v : v :=
  Closure (merge_env from_bvlProg_env_46 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v1"))
        (Fun (implode (lit "v3"))
          (If
            (Log Andalso
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
              (Ident («namespace».Short (implode (lit "v4")))))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bvl_handle_compile_seqs"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Con (some («namespace».Short (implode (lit "None")))) []])
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bvl_handle_compile_exp"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v3")))])))))

/- HOL4: from_bvlProg_env_47 = write «bvl_handle_compile_any» bvl_handle_compile_any_v from_bvlProg_env_46 -/
def from_bvlProg_env_47 : sem_env v :=
  write (implode (lit "bvl_handle_compile_any")) bvl_handle_compile_any_v from_bvlProg_env_46

/- HOL4: bvl_inline_let_op_sing_v =
  Closure (merge_env from_bvlProg_env_47 (merge_env from_bviProg_env_21 init_env)) «v3»
    (Mat
       (App Opapp
          [Var (Short «bvl_inline_let_op»); Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]])
       [(Pcon (SOME (Short «[]»)) [],
         Con (SOME (Long «explorerProg» (Short «Op»)))
           [Con (SOME (Long «explorerProg» (Short «Intop»)))
              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def bvl_inline_let_op_sing_v : v :=
  Closure (merge_env from_bvlProg_env_47 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v3"))
    (Mat
      (App Opapp
        [Ident («namespace».Short (implode (lit "bvl_inline_let_op"))),
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v3"))), Con (some («namespace».Short (implode (lit "[]")))) []]])
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 0))]],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_bvlProg_env_48 = write «bvl_inline_let_op_sing» bvl_inline_let_op_sing_v from_bvlProg_env_47 -/
def from_bvlProg_env_48 : sem_env v :=
  write (implode (lit "bvl_inline_let_op_sing")) bvl_inline_let_op_sing_v from_bvlProg_env_47

/- HOL4: bvl_inline_optimise_v =
  Closure (merge_env from_bvlProg_env_48 (merge_env from_bviProg_env_21 init_env)) «v8»
    (Fun «v7»
       (Fun «v9»
          (Mat (Var (Short «v9»))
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
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «bvl_handle_compile_any»); Var (Short «v8»)];
                                         Var (Short «v7»)]; Var (Short «v4»)];
                                   App Opapp
                                     [Var (Short «bvl_inline_let_op_sing»);
                                      App Opapp
                                        [Var (Long «List» (Short «hd»));
                                         App Opapp
                                           [Var (Short «bvl_inline_remove_ticks»);
                                            Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]]];
                                Var (Short «v1»)]]])])])]))) -/
def bvl_inline_optimise_v : v :=
  Closure (merge_env from_bvlProg_env_48 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v9"))
        (Mat (Ident («namespace».Short (implode (lit "v9"))))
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
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "bvl_handle_compile_any"))),
                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              Ident («namespace».Short (implode (lit "v4")))],
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "bvl_inline_let_op_sing"))),
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "bvl_inline_remove_ticks"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                      Ident («namespace».Short (implode (lit "v1")))]]])])])])))

/- HOL4: from_bvlProg_env_49 = write «bvl_inline_optimise» bvl_inline_optimise_v from_bvlProg_env_48 -/
def from_bvlProg_env_49 : sem_env v :=
  write (implode (lit "bvl_inline_optimise")) bvl_inline_optimise_v from_bvlProg_env_48

/- HOL4: bvl_inline_compile_inc_v =
  Closure (merge_env from_bvlProg_env_49 (merge_env from_bviProg_env_21 init_env)) «v6»
    (Fun «v8»
       (Fun «v5»
          (Fun «v4»
             (Fun «v7»
                (Let (SOME «v3»)
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «bvl_inline_tick_compile_prog»); Var (Short «v6»)]; Var (Short «v4»)];
                       Var (Short «v7»)])
                   (Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Var (Short «v2»);
                           App Opapp
                             [App Opapp
                                [Var (Long «List» (Short «map»));
                                 App Opapp
                                   [App Opapp [Var (Short «bvl_inline_optimise»); Var (Short «v8»)]; Var (Short «v5»)]];
                              Var (Short «v1»)]])])))))) -/
def bvl_inline_compile_inc_v : v :=
  Closure (merge_env from_bvlProg_env_49 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v7"))
            (Let (some (implode (lit "v3")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvl_inline_tick_compile_prog"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v4")))],
                  Ident («namespace».Short (implode (lit "v7")))])
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con none
                      [Ident («namespace».Short (implode (lit "v2"))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "bvl_inline_optimise"))),
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v5")))]],
                            Ident («namespace».Short (implode (lit "v1")))]])]))))))

/- HOL4: from_bvlProg_env_50 = write «bvl_inline_compile_inc» bvl_inline_compile_inc_v from_bvlProg_env_49 -/
def from_bvlProg_env_50 : sem_env v :=
  write (implode (lit "bvl_inline_compile_inc")) bvl_inline_compile_inc_v from_bvlProg_env_49

/- HOL4: bvl_inline_compile_prog_v =
  Closure (merge_env from_bvlProg_env_50 (merge_env from_bviProg_env_21 init_env)) «v2»
    (Fun «v4»
       (Fun «v1»
          (Fun «v3»
             (App Opapp
                [App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «bvl_inline_compile_inc»); Var (Short «v2»)]; Var (Short «v4»)];
                       Var (Short «v1»)]; Con (SOME (Short «Ln»)) []]; Var (Short «v3»)])))) -/
def bvl_inline_compile_prog_v : v :=
  Closure (merge_env from_bvlProg_env_50 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v1"))
        (Fun (implode (lit "v3"))
          (App Opapp
            [App Opapp
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bvl_inline_compile_inc"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Ident («namespace».Short (implode (lit "v1")))],
                  Con (some («namespace».Short (implode (lit "Ln")))) []],
              Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: from_bvlProg_env_51 = write «bvl_inline_compile_prog» bvl_inline_compile_prog_v from_bvlProg_env_50 -/
def from_bvlProg_env_51 : sem_env v :=
  write (implode (lit "bvl_inline_compile_prog")) bvl_inline_compile_prog_v from_bvlProg_env_50

/- HOL4: bvi_let_delete_var_v =
  Closure (merge_env from_bvlProg_env_51 (merge_env from_bviProg_env_21 init_env)) «v23»
    (Mat (Var (Short «v23»))
       [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
         Con (SOME (Long «explorerProg» (Short «Op_1»)))
           [Con (SOME (Long «explorerProg» (Short «Intop»)))
              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],
         Con (SOME (Long «explorerProg» (Short «If_3»))) [Var (Short «v4»); Var (Short «v3»); Var (Short «v2»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],
         Con (SOME (Long «explorerProg» (Short «Let_2»))) [Var (Short «v6»); Var (Short «v5»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],
         Con (SOME (Long «explorerProg» (Short «Raise_3»))) [Var (Short «v7»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],
         Con (SOME (Long «explorerProg» (Short «Tick_3»))) [Var (Short «v8»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
         Con (SOME (Long «explorerProg» (Short «Call_3»)))
           [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v14»; Pvar «v13»],
         Con (SOME (Long «explorerProg» (Short «Force_2»))) [Var (Short «v14»); Var (Short «v13»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v16»; Pvar «v15»],
         Con (SOME (Long «explorerProg» (Short «Op_1»))) [Var (Short «v16»); Var (Short «v15»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
           [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
         Con (SOME (Long «explorerProg» (Short «Letcall»)))
           [Var (Short «v21»); Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v22»],
         Con (SOME (Long «explorerProg» (Short «Return_2»))) [Var (Short «v22»)])]) -/
def bvi_let_delete_var_v : v :=
  Closure (merge_env from_bvlProg_env_51 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v23"))
    (Mat (Ident («namespace».Short (implode (lit "v23"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Lit (IntLit (int_of_num 0))]],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
            [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
            [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
              Ident («namespace».Short (implode (lit "v2")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
            [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
            [Pvar (implode (lit "v7"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
            [Ident («namespace».Short (implode (lit "v7")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
            [Pvar (implode (lit "v8"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
            [Ident («namespace».Short (implode (lit "v8")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
            [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
              Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
            [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
            [Ident («namespace».Short (implode (lit "v16"))), Ident («namespace».Short (implode (lit "v15")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
              Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
            [Ident («namespace».Short (implode (lit "v21"))), Ident («namespace».Short (implode (lit "v20"))),
              Ident («namespace».Short (implode (lit "v19"))), Ident («namespace».Short (implode (lit "v18"))),
              Ident («namespace».Short (implode (lit "v17")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
            [Pvar (implode (lit "v22"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
            [Ident («namespace».Short (implode (lit "v22")))])])

/- HOL4: from_bvlProg_env_52 = write «bvi_let_delete_var» bvi_let_delete_var_v from_bvlProg_env_51 -/
def from_bvlProg_env_52 : sem_env v :=
  write (implode (lit "bvi_let_delete_var")) bvi_let_delete_var_v from_bvlProg_env_51

/- HOL4: bvi_let_extract_v =
  Closure (merge_env from_bvlProg_env_52 (merge_env from_bviProg_env_21 init_env)) «v23»
    (Fun «v24»
       (Mat (Var (Short «v23»))
          [(Pcon (SOME (Long «explorerProg» (Short «Var_2»))) [Pvar «v1»],
            App (Arith Add IntT)
              [App (Arith Add IntT)
                 [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v24»)]]; Lit (IntLit 1)]);
           (Pcon (SOME (Long «explorerProg» (Short «If_3»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Let_2»))) [Pvar «v6»; Pvar «v5»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Raise_3»))) [Pvar «v7»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Tick_3»))) [Pvar «v8»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Call_3»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»],
            Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Force_2»))) [Pvar «v14»; Pvar «v13»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Op_1»))) [Pvar «v16»; Pvar «v15»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Letcall»)))
              [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],Lit (IntLit 0));
           (Pcon (SOME (Long «explorerProg» (Short «Return_2»))) [Pvar «v22»],Lit (IntLit 0))])) -/
def bvi_let_extract_v : v :=
  Closure (merge_env from_bvlProg_env_52 (merge_env from_bviProg_env_21 init_env)) (implode (lit "v23"))
    (Fun (implode (lit "v24"))
      (Mat (Ident («namespace».Short (implode (lit "v23"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_2")))))
              [Pvar (implode (lit "v1"))],
            App (Arith ast.Add IntT)
              [App (Arith ast.Add IntT)
                  [Ident («namespace».Short (implode (lit "v1"))),
                    App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v24")))]],
                Lit (IntLit (int_of_num 1))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_3")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_2")))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_3")))))
              [Pvar (implode (lit "v7"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_3")))))
              [Pvar (implode (lit "v8"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_3")))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Force_2")))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_1")))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letcall")))))
              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
            Lit (IntLit (int_of_num 0))),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Return_2")))))
              [Pvar (implode (lit "v22"))],
            Lit (IntLit (int_of_num 0)))]))

/- HOL4: from_bvlProg_env_53 = write «bvi_let_extract» bvi_let_extract_v from_bvlProg_env_52 -/
def from_bvlProg_env_53 : sem_env v :=
  write (implode (lit "bvi_let_extract")) bvi_let_extract_v from_bvlProg_env_52

/- HOL4: bvi_let_extract_list_v =
  Recclosure (merge_env from_bvlProg_env_53 (merge_env from_bviProg_env_21 init_env))
    [(«bvi_let_extract_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [App Opapp [Var (Short «bvi_let_extract»); Var (Short «v2»)]; Var (Short «v1»)];
             App Opapp [Var (Short «bvi_let_extract_list»); Var (Short «v1»)]])])] «bvi_let_extract_list» -/
def bvi_let_extract_list_v : v :=
  Recclosure (merge_env from_bvlProg_env_53 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "bvi_let_extract_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bvi_let_extract"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "bvi_let_extract_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "bvi_let_extract_list"))

/- HOL4: from_bvlProg_env_54 = write «bvi_let_extract_list» bvi_let_extract_list_v from_bvlProg_env_53 -/
def from_bvlProg_env_54 : sem_env v :=
  write (implode (lit "bvi_let_extract_list")) bvi_let_extract_list_v from_bvlProg_env_53

/- HOL4: rich_list_replicate_4_v =
  Recclosure (merge_env from_bvlProg_env_54 (merge_env from_bviProg_env_21 init_env))
    [(«rich_list_replicate_4»,«v1»,
      Fun «v2»
        (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
           (Con (SOME (Short «::»))
              [Var (Short «v2»);
               App Opapp
                 [App Opapp
                    [Var (Short «rich_list_replicate_4»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                  Var (Short «v2»)]])))] «rich_list_replicate_4» -/
def rich_list_replicate_4_v : v :=
  Recclosure (merge_env from_bvlProg_env_54 (merge_env from_bviProg_env_21 init_env))
    [(implode (lit "rich_list_replicate_4"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Short (implode (lit "[]")))) [])
            (Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "rich_list_replicate_4"))),
                        App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                    Ident («namespace».Short (implode (lit "v2")))]])))]
    (implode (lit "rich_list_replicate_4"))

/- HOL4: from_bvlProg_env_55 = write «rich_list_replicate_4» rich_list_replicate_4_v from_bvlProg_env_54 -/
def from_bvlProg_env_55 : sem_env v :=
  write (implode (lit "rich_list_replicate_4")) rich_list_replicate_4_v from_bvlProg_env_54

end from_bvlProg
