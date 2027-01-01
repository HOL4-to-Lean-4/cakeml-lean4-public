import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.PackedCv
import CakeML.Compiler.Dafny.DafnyToCakeml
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
import CakeML.Semantics.Ast
import CakeML.Semantics.Namespace
import CakeML.Semantics.SemanticPrimitives
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Compiler.Dafny.Translation.Generated.SexpToDafnyProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_to_cakemlProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE)
open ast (App Arith Con Fun Ident If IntLit IntT Let Lit Mat Opapp Pcon Pvar StrLit Test Word8 arith dec exp op pat prim_type test)
open dafny_to_cakeml (cml_dec_to_string_body cml_dec_to_string_dlet cml_dec_to_string_name cml_dec_to_string_param cml_int_to_string_body cml_int_to_string_dlet cml_int_to_string_name cml_int_to_string_param cml_nat_to_string_body cml_nat_to_string_dletrec cml_nat_to_string_name cml_nat_to_string_param)
open ml_prog (eval_rel init_env merge_env write)
open ml_translator (STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env state store_v v)
open sexp_to_dafnyProg (sexp_to_dafnyProg_env_31)

/- HOL4: cml_list_v =
  Recclosure (merge_env sexp_to_dafnyProg_env_31 init_env)
    [(«cml_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],
          Con (SOME (Long «Ast» (Short «Con»)))
            [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
             Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Con»)))
            [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
             Con (SOME (Short «::»))
               [Var (Short «v2»);
                Con (SOME (Short «::»))
                  [App Opapp [Var (Short «cml_list»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])])] «cml_list» -/
def cml_list_v : v :=
  Recclosure (merge_env sexp_to_dafnyProg_env_31 init_env)
    [(implode (lit "cml_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [Lit (StrLit (implode (lit "[]")))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [Lit (StrLit (implode (lit "::")))]],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "cml_list"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])])]
    (implode (lit "cml_list"))

/- HOL4: dafny_to_cakemlProg_env = write «cml_list» cml_list_v sexp_to_dafnyProg_env_31 -/
def dafny_to_cakemlProg_env : sem_env v :=
  write (implode (lit "cml_list")) cml_list_v sexp_to_dafnyProg_env_31

/- HOL4: STRING_TYPE cml_dec_to_string_name cml_dec_to_string_name_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env init_env) (Lit (StrLit «dec_to_string»))
      (build_state (refs ++ refs') po') cml_dec_to_string_name_v ∧
    (no_change_refs (Lit (StrLit «dec_to_string»)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_dec_to_string_name_v : v := (HOL.Aux.specPick fun x => STRING_TYPE cml_dec_to_string_name x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env init_env)
          (Lit (StrLit (implode (lit "dec_to_string")))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit "dec_to_string")))) → refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_0 = write «cml_dec_to_string_name» cml_dec_to_string_name_v dafny_to_cakemlProg_env -/
def dafny_to_cakemlProg_env_0 : sem_env v :=
  write (implode (lit "cml_dec_to_string_name")) cml_dec_to_string_name_v dafny_to_cakemlProg_env

/- HOL4: STRING_TYPE cml_dec_to_string_param cml_dec_to_string_param_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_0 init_env) (Lit (StrLit «n»))
      (build_state (refs ++ refs') po') cml_dec_to_string_param_v ∧ (no_change_refs (Lit (StrLit «n»)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_dec_to_string_param_v : v := (HOL.Aux.specPick fun x => STRING_TYPE cml_dec_to_string_param x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_0 init_env) (Lit (StrLit (implode (lit "n"))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit "n")))) → refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_1 = write «cml_dec_to_string_param» cml_dec_to_string_param_v dafny_to_cakemlProg_env_0 -/
def dafny_to_cakemlProg_env_1 : sem_env v :=
  write (implode (lit "cml_dec_to_string_param")) cml_dec_to_string_param_v dafny_to_cakemlProg_env_0

/- HOL4: EXP_TYPE cml_dec_to_string_body cml_dec_to_string_body_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_1 init_env)
      (Con (SOME (Long «Ast» (Short «App»)))
         [Con (SOME (Long «Ast» (Short «Implode»))) [];
          Con (SOME (Short «::»))
            [Con (SOME (Long «Ast» (Short «Con»)))
               [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «App»)))
                     [Con (SOME (Long «Ast» (Short «Fromto»)))
                        [Con (SOME (Long «Ast» (Short «Intt»))) []; Con (SOME (Long «Ast» (Short «Chart»))) []];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Arith»)))
                              [Con (SOME (Long «Ast» (Short «Add»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                 [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 48)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                  Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                         Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]])
      (build_state (refs ++ refs') po') cml_dec_to_string_body_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «App»)))
          [Con (SOME (Long «Ast» (Short «Implode»))) [];
           Con (SOME (Short «::»))
             [Con (SOME (Long «Ast» (Short «Con»)))
                [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «App»)))
                      [Con (SOME (Long «Ast» (Short «Fromto»)))
                         [Con (SOME (Long «Ast» (Short «Intt»))) []; Con (SOME (Long «Ast» (Short «Chart»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «App»)))
                            [Con (SOME (Long «Ast» (Short «Arith»)))
                               [Con (SOME (Long «Ast» (Short «Add»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «Lit»)))
                                  [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 48)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Ident»)))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                   Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Con»)))
                         [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                          Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_dec_to_string_body_v : v := (HOL.Aux.specPick fun x => EXP_TYPE cml_dec_to_string_body x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_1 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode"))))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Con (some («namespace».Short (implode (lit "Some"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Lit (StrLit (implode (lit "::")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Fromto")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Intt")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Chart")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Arith")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Add")))))
                                            [],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Intt")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lit")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Intlit")))))
                                                [Lit (IntLit (int_of_num 48))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Ident")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Short")))))
                                                    [Lit (StrLit (implode (lit "n")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [Lit (StrLit (implode (lit "[]")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                      [Con (some («namespace».Short (implode (lit "Some"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Lit (StrLit (implode (lit "::")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Fromto")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Intt")))))
                                      [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Chart")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Arith")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Add")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Intt")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lit")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Intlit")))))
                                                  [Lit (IntLit (int_of_num 48))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [Lit (StrLit (implode (lit "n")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Con")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Lit (StrLit (implode (lit "[]")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_2 = write «cml_dec_to_string_body» cml_dec_to_string_body_v dafny_to_cakemlProg_env_1 -/
def dafny_to_cakemlProg_env_2 : sem_env v :=
  write (implode (lit "cml_dec_to_string_body")) cml_dec_to_string_body_v dafny_to_cakemlProg_env_1

/- HOL4: DEC_TYPE cml_dec_to_string_dlet cml_dec_to_string_dlet_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_2 init_env)
      (Con (SOME (Long «Ast» (Short «Dlet»)))
         [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
          Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «dec_to_string»)];
          Con (SOME (Long «Ast» (Short «Fun»)))
            [Lit (StrLit «n»);
             Con (SOME (Long «Ast» (Short «App»)))
               [Con (SOME (Long «Ast» (Short «Implode»))) [];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «App»)))
                           [Con (SOME (Long «Ast» (Short «Fromto»)))
                              [Con (SOME (Long «Ast» (Short «Intt»))) []; Con (SOME (Long «Ast» (Short «Chart»))) []];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Arith»)))
                                    [Con (SOME (Long «Ast» (Short «Add»))) [];
                                     Con (SOME (Long «Ast» (Short «Intt»))) []];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                       [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 48)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                        Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Con»)))
                              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                               Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]])
      (build_state (refs ++ refs') po') cml_dec_to_string_dlet_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «Dlet»)))
          [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
           Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «dec_to_string»)];
           Con (SOME (Long «Ast» (Short «Fun»)))
             [Lit (StrLit «n»);
              Con (SOME (Long «Ast» (Short «App»)))
                [Con (SOME (Long «Ast» (Short «Implode»))) [];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Con»)))
                      [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «App»)))
                            [Con (SOME (Long «Ast» (Short «Fromto»)))
                               [Con (SOME (Long «Ast» (Short «Intt»))) []; Con (SOME (Long «Ast» (Short «Chart»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «App»)))
                                  [Con (SOME (Long «Ast» (Short «Arith»)))
                                     [Con (SOME (Long «Ast» (Short «Add»))) [];
                                      Con (SOME (Long «Ast» (Short «Intt»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Lit»)))
                                        [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 48)]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Ident»)))
                                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                         Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Con»)))
                               [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_dec_to_string_dlet_v : v := (HOL.Aux.specPick fun x => DEC_TYPE cml_dec_to_string_dlet x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_2 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Lit (StrLit (implode (lit "dec_to_string")))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Lit (StrLit (implode (lit "n"))),
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode")))))
                        [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                            [Con (some («namespace».Short (implode (lit "Some"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Short")))))
                                    [Lit (StrLit (implode (lit "::")))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Fromto")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Intt")))))
                                            [],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Chart")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Arith")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Add")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Intt")))))
                                                    []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lit")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Intlit")))))
                                                        [Lit (IntLit (int_of_num 48))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Ident")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [Lit (StrLit (implode (lit "n")))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [Lit (StrLit (implode (lit "[]")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [Lit (StrLit (implode (lit "dec_to_string")))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Lit (StrLit (implode (lit "n"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Lit (StrLit (implode (lit "::")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fromto")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Intt")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Chart")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Arith")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Add")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Intt")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lit")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Intlit")))))
                                                          [Lit (IntLit (int_of_num 48))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ident")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [Lit (StrLit (implode (lit "n")))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [Lit (StrLit (implode (lit "[]")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]) →
          refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_3 = write «cml_dec_to_string_dlet» cml_dec_to_string_dlet_v dafny_to_cakemlProg_env_2 -/
def dafny_to_cakemlProg_env_3 : sem_env v :=
  write (implode (lit "cml_dec_to_string_dlet")) cml_dec_to_string_dlet_v dafny_to_cakemlProg_env_2

/- HOL4: STRING_TYPE cml_nat_to_string_name cml_nat_to_string_name_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_3 init_env) (Lit (StrLit «nat_to_string»))
      (build_state (refs ++ refs') po') cml_nat_to_string_name_v ∧
    (no_change_refs (Lit (StrLit «nat_to_string»)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_nat_to_string_name_v : v := (HOL.Aux.specPick fun x => STRING_TYPE cml_nat_to_string_name x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_3 init_env)
          (Lit (StrLit (implode (lit "nat_to_string")))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit "nat_to_string")))) → refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_4 = write «cml_nat_to_string_name» cml_nat_to_string_name_v dafny_to_cakemlProg_env_3 -/
def dafny_to_cakemlProg_env_4 : sem_env v :=
  write (implode (lit "cml_nat_to_string_name")) cml_nat_to_string_name_v dafny_to_cakemlProg_env_3

/- HOL4: STRING_TYPE cml_nat_to_string_param cml_nat_to_string_param_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_4 init_env) (Lit (StrLit «n»))
      (build_state (refs ++ refs') po') cml_nat_to_string_param_v ∧ (no_change_refs (Lit (StrLit «n»)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_nat_to_string_param_v : v := (HOL.Aux.specPick fun x => STRING_TYPE cml_nat_to_string_param x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_4 init_env) (Lit (StrLit (implode (lit "n"))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit "n")))) → refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_5 = write «cml_nat_to_string_param» cml_nat_to_string_param_v dafny_to_cakemlProg_env_4 -/
def dafny_to_cakemlProg_env_5 : sem_env v :=
  write (implode (lit "cml_nat_to_string_param")) cml_nat_to_string_param_v dafny_to_cakemlProg_env_4

/- HOL4: EXP_TYPE cml_nat_to_string_body cml_nat_to_string_body_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_5 init_env)
      (Con (SOME (Long «Ast» (Short «If»)))
         [Con (SOME (Long «Ast» (Short «App»)))
            [Con (SOME (Long «Ast» (Short «Test»)))
               [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                Con (SOME (Long «Ast» (Short «Intt»))) []];
             Con (SOME (Short «::»))
               [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                   Con (SOME (Short «[]»)) []]]];
          Con (SOME (Long «Ast» (Short «App»)))
            [Con (SOME (Long «Ast» (Short «Opapp»))) [];
             Con (SOME (Short «::»))
               [Con (SOME (Long «Ast» (Short «Ident»)))
                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «dec_to_string»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                   Con (SOME (Short «[]»)) []]]];
          Con (SOME (Long «Ast» (Short «App»)))
            [Con (SOME (Long «Ast» (Short «Strcat»))) [];
             Con (SOME (Short «::»))
               [Con (SOME (Long «Ast» (Short «Con»)))
                  [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Arith»)))
                                    [Con (SOME (Long «Ast» (Short «Div_1»)))
                                       [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                     Con (SOME (Long «Ast» (Short «Intt»))) []];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Lit»)))
                                          [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                                        Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «Con»)))
                           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «dec_to_string»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «App»)))
                                          [Con (SOME (Long «Ast» (Short «Arith»)))
                                             [Con (SOME (Long «Ast» (Short «Mod»)))
                                                [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                              Con (SOME (Long «Ast» (Short «Intt»))) []];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                                   [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                                                 Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Con»)))
                                    [Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]) (build_state (refs ++ refs') po')
      cml_nat_to_string_body_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «If»)))
          [Con (SOME (Long «Ast» (Short «App»)))
             [Con (SOME (Long «Ast» (Short «Test»)))
                [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                 Con (SOME (Long «Ast» (Short «Intt»))) []];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «Ast» (Short «App»)))
             [Con (SOME (Long «Ast» (Short «Opapp»))) [];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Ident»)))
                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «dec_to_string»)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «Ast» (Short «App»)))
             [Con (SOME (Long «Ast» (Short «Strcat»))) [];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Con»)))
                   [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «App»)))
                         [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Ident»)))
                               [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «App»)))
                                  [Con (SOME (Long «Ast» (Short «Arith»)))
                                     [Con (SOME (Long «Ast» (Short «Div_1»)))
                                        [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                      Con (SOME (Long «Ast» (Short «Intt»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Ident»)))
                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Lit»)))
                                           [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                                         Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «Con»)))
                            [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «App»)))
                                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Ident»)))
                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «dec_to_string»)]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «App»)))
                                           [Con (SOME (Long «Ast» (Short «Arith»)))
                                              [Con (SOME (Long «Ast» (Short «Mod»)))
                                                 [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                               Con (SOME (Long «Ast» (Short «Intt»))) []];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Lit»)))
                                                    [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                                                  Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Con»)))
                                     [Con (SOME (Short «Some»))
                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                      Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_nat_to_string_body_v : v := (HOL.Aux.specPick fun x => EXP_TYPE cml_nat_to_string_body x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_5 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt")))))
                            []],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Lit (StrLit (implode (lit "n")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Intlit")))))
                                [Lit (IntLit (int_of_num 10))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Lit (StrLit (implode (lit "dec_to_string")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "n")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                        [Con (some («namespace».Short (implode (lit "Some"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "::")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opapp")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Lit (StrLit (implode (lit "nat_to_string")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Arith")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Div_1")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Rounddown")))))
                                                        []],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Intt")))))
                                                    []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Ident")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Short")))))
                                                        [Lit (StrLit (implode (lit "n")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Lit")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Intlit")))))
                                                            [Lit (IntLit (int_of_num 10))]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Con")))))
                                    [Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Lit (StrLit (implode (lit "::")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Opapp")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Ident")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Short")))))
                                                        [Lit (StrLit (implode (lit "dec_to_string")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "App")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Arith")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Mod")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short
                                                                          (implode (lit "Rounddown")))))
                                                                    []],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Intt")))))
                                                                []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Ident")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Short")))))
                                                                    [Lit (StrLit (implode (lit "n")))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Lit")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Intlit")))))
                                                                        [Lit (IntLit (int_of_num 10))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Con")))))
                                                [Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Short")))))
                                                        [Lit (StrLit (implode (lit "[]")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt")))))
                              []],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                          []],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Lit (StrLit (implode (lit "n")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Intlit")))))
                                  [Lit (IntLit (int_of_num 10))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Lit (StrLit (implode (lit "dec_to_string")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [Lit (StrLit (implode (lit "n")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat")))))
                      [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [Lit (StrLit (implode (lit "::")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opapp")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [Lit (StrLit (implode (lit "nat_to_string")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Arith")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Div_1")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Rounddown")))))
                                                          []],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Intt")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Ident")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [Lit (StrLit (implode (lit "n")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Lit")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Intlit")))))
                                                              [Lit (IntLit (int_of_num 10))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Con")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [Lit (StrLit (implode (lit "::")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Opapp")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Ident")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [Lit (StrLit (implode (lit "dec_to_string")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "App")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Arith")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Mod")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Rounddown")))))
                                                                      []],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Intt")))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Ident")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Short")))))
                                                                      [Lit (StrLit (implode (lit "n")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Lit")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Intlit")))))
                                                                          [Lit (IntLit (int_of_num 10))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Con")))))
                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [Lit (StrLit (implode (lit "[]")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]) →
          refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_6 = write «cml_nat_to_string_body» cml_nat_to_string_body_v dafny_to_cakemlProg_env_5 -/
def dafny_to_cakemlProg_env_6 : sem_env v :=
  write (implode (lit "cml_nat_to_string_body")) cml_nat_to_string_body_v dafny_to_cakemlProg_env_5

/- HOL4: DEC_TYPE cml_nat_to_string_dletrec cml_nat_to_string_dletrec_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_6 init_env)
      (Con (SOME (Long «Ast» (Short «Dletrec»)))
         [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
          Con (SOME (Short «::»))
            [Tuple
               [Lit (StrLit «nat_to_string»);
                Tuple
                  [Lit (StrLit «n»);
                   Con (SOME (Long «Ast» (Short «If»)))
                     [Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Test»)))
                           [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                            Con (SOME (Long «Ast» (Short «Intt»))) []];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                 [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                               Con (SOME (Short «[]»)) []]]];
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «dec_to_string»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                               Con (SOME (Short «[]»)) []]]];
                      Con (SOME (Long «Ast» (Short «App»)))
                        [Con (SOME (Long «Ast» (Short «Strcat»))) [];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Con»)))
                              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «App»)))
                                    [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «App»)))
                                             [Con (SOME (Long «Ast» (Short «Arith»)))
                                                [Con (SOME (Long «Ast» (Short «Div_1»)))
                                                   [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                                 Con (SOME (Long «Ast» (Short «Intt»))) []];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Lit»)))
                                                      [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                                                    Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Con»)))
                                       [Con (SOME (Short «Some»))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «App»)))
                                             [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                   [Con (SOME (Long «Ast» (Short «Short»)))
                                                      [Lit (StrLit «dec_to_string»)]];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «App»)))
                                                      [Con (SOME (Long «Ast» (Short «Arith»)))
                                                         [Con (SOME (Long «Ast» (Short «Mod»)))
                                                            [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                                          Con (SOME (Long «Ast» (Short «Intt»))) []];
                                                       Con (SOME (Short «::»))
                                                         [Con (SOME (Long «Ast» (Short «Ident»)))
                                                            [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «Ast» (Short «Lit»)))
                                                               [Con (SOME (Long «Ast» (Short «Intlit»)))
                                                                  [Lit (IntLit 10)]]; Con (SOME (Short «[]»)) []]]];
                                                    Con (SOME (Short «[]»)) []]]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Con»)))
                                                [Con (SOME (Short «Some»))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                                 Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                                     Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]]];
             Con (SOME (Short «[]»)) []]]) (build_state (refs ++ refs') po') cml_nat_to_string_dletrec_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «Dletrec»)))
          [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
           Con (SOME (Short «::»))
             [Tuple
                [Lit (StrLit «nat_to_string»);
                 Tuple
                   [Lit (StrLit «n»);
                    Con (SOME (Long «Ast» (Short «If»)))
                      [Con (SOME (Long «Ast» (Short «App»)))
                         [Con (SOME (Long «Ast» (Short «Test»)))
                            [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                             Con (SOME (Long «Ast» (Short «Intt»))) []];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Ident»)))
                               [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «Lit»)))
                                  [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                                Con (SOME (Short «[]»)) []]]];
                       Con (SOME (Long «Ast» (Short «App»)))
                         [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Ident»)))
                               [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «dec_to_string»)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «Ident»)))
                                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                Con (SOME (Short «[]»)) []]]];
                       Con (SOME (Long «Ast» (Short «App»)))
                         [Con (SOME (Long «Ast» (Short «Strcat»))) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Con»)))
                               [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «App»)))
                                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Ident»)))
                                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «App»)))
                                              [Con (SOME (Long «Ast» (Short «Arith»)))
                                                 [Con (SOME (Long «Ast» (Short «Div_1»)))
                                                    [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                                  Con (SOME (Long «Ast» (Short «Intt»))) []];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                                       [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 10)]];
                                                     Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Con»)))
                                        [Con (SOME (Short «Some»))
                                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «App»)))
                                              [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                                    [Con (SOME (Long «Ast» (Short «Short»)))
                                                       [Lit (StrLit «dec_to_string»)]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «App»)))
                                                       [Con (SOME (Long «Ast» (Short «Arith»)))
                                                          [Con (SOME (Long «Ast» (Short «Mod»)))
                                                             [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                                           Con (SOME (Long «Ast» (Short «Intt»))) []];
                                                        Con (SOME (Short «::»))
                                                          [Con (SOME (Long «Ast» (Short «Ident»)))
                                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «n»)]];
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Long «Ast» (Short «Lit»)))
                                                                [Con (SOME (Long «Ast» (Short «Intlit»)))
                                                                   [Lit (IntLit 10)]]; Con (SOME (Short «[]»)) []]]];
                                                     Con (SOME (Short «[]»)) []]]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Con»)))
                                                 [Con (SOME (Short «Some»))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                                  Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                                      Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]]]];
              Con (SOME (Short «[]»)) []]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_nat_to_string_dletrec_v : v := (HOL.Aux.specPick fun x => DEC_TYPE cml_nat_to_string_dletrec x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_6 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [Lit (StrLit (implode (lit "nat_to_string"))),
                      Con none
                        [Lit (StrLit (implode (lit "n"))),
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Test")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Compare")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lt")))))
                                            []],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intt")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Lit (StrLit (implode (lit "n")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Lit")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Intlit")))))
                                                [Lit (IntLit (int_of_num 10))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opapp")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Lit (StrLit (implode (lit "dec_to_string")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Ident")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [Lit (StrLit (implode (lit "n")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Strcat")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [Lit (StrLit (implode (lit "::")))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "App")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Opapp")))))
                                                    [],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Ident")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [Lit (StrLit (implode (lit "nat_to_string")))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "App")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Arith")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Div_1")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Rounddown")))))
                                                                        []],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Intt")))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Ident")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [Lit (StrLit (implode (lit "n")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Lit")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Intlit")))))
                                                                            [Lit (IntLit (int_of_num 10))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Con")))))
                                                    [Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [Lit (StrLit (implode (lit "::")))]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "App")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Opapp")))))
                                                                [],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Ident")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [Lit
                                                                            (StrLit
                                                                              (implode (lit "dec_to_string")))]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "App")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Arith")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Mod")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode
                                                                                            (lit "Rounddown")))))
                                                                                    []],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Intt")))))
                                                                                []],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "::"))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Ident")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [Lit
                                                                                        (StrLit
                                                                                          (implode (lit "n")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Lit")))))
                                                                                    [Con
                                                                                        (some
                                                                                          («namespace».Long
                                                                                            (implode (lit "Ast"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "Intlit")))))
                                                                                        [Lit
                                                                                            (IntLit
                                                                                              (int_of_num 10))]],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "[]"))))
                                                                        []]]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Con")))))
                                                                [Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [Lit (StrLit (implode (lit "[]")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con none
                      [Lit (StrLit (implode (lit "nat_to_string"))),
                        Con none
                          [Lit (StrLit (implode (lit "n"))),
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Test")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Compare")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lt")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Intt")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [Lit (StrLit (implode (lit "n")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lit")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Intlit")))))
                                                  [Lit (IntLit (int_of_num 10))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Opapp")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [Lit (StrLit (implode (lit "dec_to_string")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [Lit (StrLit (implode (lit "n")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Strcat")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [Lit (StrLit (implode (lit "::")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Opapp")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Ident")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [Lit (StrLit (implode (lit "nat_to_string")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "App")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Arith")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Div_1")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Rounddown")))))
                                                                          []],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Intt")))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [Lit (StrLit (implode (lit "n")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lit")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Intlit")))))
                                                                              [Lit (IntLit (int_of_num 10))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Con")))))
                                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Short")))))
                                                              [Lit (StrLit (implode (lit "::")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "App")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Opapp")))))
                                                                  [],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [Lit
                                                                              (StrLit
                                                                                (implode (lit "dec_to_string")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "App")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Arith")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Mod")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit "Rounddown")))))
                                                                                      []],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Intt")))))
                                                                                  []],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Ident")))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Short")))))
                                                                                      [Lit
                                                                                          (StrLit
                                                                                            (implode (lit "n")))]],
                                                                                Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "::"))))
                                                                                  [Con
                                                                                      (some
                                                                                        («namespace».Long
                                                                                          (implode (lit "Ast"))
                                                                                          («namespace».Short
                                                                                            (implode (lit "Lit")))))
                                                                                      [Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode (lit "Ast"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Intlit")))))
                                                                                          [Lit
                                                                                              (IntLit
                                                                                                (int_of_num 10))]],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "[]"))))
                                                                                      []]]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Con")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Short (implode (lit "Some"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [Lit (StrLit (implode (lit "[]")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_7 = write «cml_nat_to_string_dletrec» cml_nat_to_string_dletrec_v dafny_to_cakemlProg_env_6 -/
def dafny_to_cakemlProg_env_7 : sem_env v :=
  write (implode (lit "cml_nat_to_string_dletrec")) cml_nat_to_string_dletrec_v dafny_to_cakemlProg_env_6

/- HOL4: STRING_TYPE cml_int_to_string_name cml_int_to_string_name_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_7 init_env) (Lit (StrLit «int_to_string»))
      (build_state (refs ++ refs') po') cml_int_to_string_name_v ∧
    (no_change_refs (Lit (StrLit «int_to_string»)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_int_to_string_name_v : v := (HOL.Aux.specPick fun x => STRING_TYPE cml_int_to_string_name x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_7 init_env)
          (Lit (StrLit (implode (lit "int_to_string")))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit "int_to_string")))) → refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_8 = write «cml_int_to_string_name» cml_int_to_string_name_v dafny_to_cakemlProg_env_7 -/
def dafny_to_cakemlProg_env_8 : sem_env v :=
  write (implode (lit "cml_int_to_string_name")) cml_int_to_string_name_v dafny_to_cakemlProg_env_7

/- HOL4: STRING_TYPE cml_int_to_string_param cml_int_to_string_param_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_8 init_env) (Lit (StrLit «i»))
      (build_state (refs ++ refs') po') cml_int_to_string_param_v ∧ (no_change_refs (Lit (StrLit «i»)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_int_to_string_param_v : v := (HOL.Aux.specPick fun x => STRING_TYPE cml_int_to_string_param x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_8 init_env) (Lit (StrLit (implode (lit "i"))))
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (StrLit (implode (lit "i")))) → refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_9 = write «cml_int_to_string_param» cml_int_to_string_param_v dafny_to_cakemlProg_env_8 -/
def dafny_to_cakemlProg_env_9 : sem_env v :=
  write (implode (lit "cml_int_to_string_param")) cml_int_to_string_param_v dafny_to_cakemlProg_env_8

/- HOL4: EXP_TYPE cml_int_to_string_body cml_int_to_string_body_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_9 init_env)
      (Con (SOME (Long «Ast» (Short «If»)))
         [Con (SOME (Long «Ast» (Short «App»)))
            [Con (SOME (Long «Ast» (Short «Test»)))
               [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                Con (SOME (Long «Ast» (Short «Intt»))) []];
             Con (SOME (Short «::»))
               [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                   Con (SOME (Short «[]»)) []]]];
          Con (SOME (Long «Ast» (Short «App»)))
            [Con (SOME (Long «Ast» (Short «Strcat»))) [];
             Con (SOME (Short «::»))
               [Con (SOME (Long «Ast» (Short «Con»)))
                  [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Lit»)))
                        [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «-»)]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «Con»)))
                           [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «App»)))
                                          [Con (SOME (Long «Ast» (Short «Arith»)))
                                             [Con (SOME (Long «Ast» (Short «Sub»))) [];
                                              Con (SOME (Long «Ast» (Short «Intt»))) []];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Lit»)))
                                                [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                                                 Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Con»)))
                                    [Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                     Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                         Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
          Con (SOME (Long «Ast» (Short «App»)))
            [Con (SOME (Long «Ast» (Short «Opapp»))) [];
             Con (SOME (Short «::»))
               [Con (SOME (Long «Ast» (Short «Ident»)))
                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                Con (SOME (Short «::»))
                  [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                   Con (SOME (Short «[]»)) []]]]]) (build_state (refs ++ refs') po') cml_int_to_string_body_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «If»)))
          [Con (SOME (Long «Ast» (Short «App»)))
             [Con (SOME (Long «Ast» (Short «Test»)))
                [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                 Con (SOME (Long «Ast» (Short «Intt»))) []];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «Ast» (Short «App»)))
             [Con (SOME (Long «Ast» (Short «Strcat»))) [];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Con»)))
                   [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Lit»)))
                         [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «-»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «Con»)))
                            [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «App»)))
                                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «Ident»)))
                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «App»)))
                                           [Con (SOME (Long «Ast» (Short «Arith»)))
                                              [Con (SOME (Long «Ast» (Short «Sub»))) [];
                                               Con (SOME (Long «Ast» (Short «Intt»))) []];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «Lit»)))
                                                 [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «Ast» (Short «Ident»)))
                                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                                                  Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «Ast» (Short «Con»)))
                                     [Con (SOME (Short «Some»))
                                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                      Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «Ast» (Short «App»)))
             [Con (SOME (Long «Ast» (Short «Opapp»))) [];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «Ident»)))
                   [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                    Con (SOME (Short «[]»)) []]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_int_to_string_body_v : v := (HOL.Aux.specPick fun x => EXP_TYPE cml_int_to_string_body x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_9 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt")))))
                            []],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Lit (StrLit (implode (lit "i")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Intlit")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                        [Con (some («namespace».Short (implode (lit "Some"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "::")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Strlit")))))
                                    [Lit (StrLit (implode (lit "-")))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Con")))))
                                    [Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Lit (StrLit (implode (lit "::")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Opapp")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Ident")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Short")))))
                                                        [Lit (StrLit (implode (lit "nat_to_string")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "App")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Arith")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Sub")))))
                                                                [],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Intt")))))
                                                                []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Lit")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Intlit")))))
                                                                    [Lit (IntLit (int_of_num 0))]],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Ident")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Short")))))
                                                                        [Lit (StrLit (implode (lit "i")))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Con")))))
                                                [Con (some («namespace».Short (implode (lit "Some"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Short")))))
                                                        [Lit (StrLit (implode (lit "[]")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Lit (StrLit (implode (lit "nat_to_string")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "i")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt")))))
                              []],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                          []],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Lit (StrLit (implode (lit "i")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Intlit")))))
                                  [Lit (IntLit (int_of_num 0))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat")))))
                      [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [Lit (StrLit (implode (lit "::")))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Lit")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Strlit")))))
                                      [Lit (StrLit (implode (lit "-")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Con")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [Lit (StrLit (implode (lit "::")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Opapp")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Ident")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [Lit (StrLit (implode (lit "nat_to_string")))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "App")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Arith")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Sub")))))
                                                                  [],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Intt")))))
                                                                  []],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Lit")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Intlit")))))
                                                                      [Lit (IntLit (int_of_num 0))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Ident")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [Lit (StrLit (implode (lit "i")))]],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Con")))))
                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Short")))))
                                                          [Lit (StrLit (implode (lit "[]")))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Lit (StrLit (implode (lit "nat_to_string")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [Lit (StrLit (implode (lit "i")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]) →
          refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_10 = write «cml_int_to_string_body» cml_int_to_string_body_v dafny_to_cakemlProg_env_9 -/
def dafny_to_cakemlProg_env_10 : sem_env v :=
  write (implode (lit "cml_int_to_string_body")) cml_int_to_string_body_v dafny_to_cakemlProg_env_9

/- HOL4: DEC_TYPE cml_int_to_string_dlet cml_int_to_string_dlet_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_10 init_env)
      (Con (SOME (Long «Ast» (Short «Dlet»)))
         [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
          Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «int_to_string»)];
          Con (SOME (Long «Ast» (Short «Fun»)))
            [Lit (StrLit «i»);
             Con (SOME (Long «Ast» (Short «If»)))
               [Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Test»)))
                     [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                      Con (SOME (Long «Ast» (Short «Intt»))) []];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «Lit»)))
                           [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]]];
                Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Strcat»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Con»)))
                        [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «Ast» (Short «Lit»)))
                              [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «-»)]];
                            Con (SOME (Short «::»))
                              [Con (SOME (Long «Ast» (Short «Con»)))
                                 [Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «App»)))
                                       [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                        Con (SOME (Short «::»))
                                          [Con (SOME (Long «Ast» (Short «Ident»)))
                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «App»)))
                                                [Con (SOME (Long «Ast» (Short «Arith»)))
                                                   [Con (SOME (Long «Ast» (Short «Sub»))) [];
                                                    Con (SOME (Long «Ast» (Short «Intt»))) []];
                                                 Con (SOME (Short «::»))
                                                   [Con (SOME (Long «Ast» (Short «Lit»)))
                                                      [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                                    Con (SOME (Short «::»))
                                                      [Con (SOME (Long «Ast» (Short «Ident»)))
                                                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                                                       Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «Con»)))
                                          [Con (SOME (Short «Some»))
                                             [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                           Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                               Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «Ident»)))
                           [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]]; Con (SOME (Short «[]»)) []]]]]]])
      (build_state (refs ++ refs') po') cml_int_to_string_dlet_v ∧
    (no_change_refs
       (Con (SOME (Long «Ast» (Short «Dlet»)))
          [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
           Con (SOME (Long «Ast» (Short «Pvar»))) [Lit (StrLit «int_to_string»)];
           Con (SOME (Long «Ast» (Short «Fun»)))
             [Lit (StrLit «i»);
              Con (SOME (Long «Ast» (Short «If»)))
                [Con (SOME (Long «Ast» (Short «App»)))
                   [Con (SOME (Long «Ast» (Short «Test»)))
                      [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                       Con (SOME (Long «Ast» (Short «Intt»))) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Ident»)))
                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «Lit»)))
                            [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Long «Ast» (Short «App»)))
                   [Con (SOME (Long «Ast» (Short «Strcat»))) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Con»)))
                         [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Lit»)))
                               [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «-»)]];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «Con»)))
                                  [Con (SOME (Short «Some»))
                                     [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «::»)]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «Ast» (Short «App»)))
                                        [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «Ast» (Short «Ident»)))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «Ast» (Short «App»)))
                                                 [Con (SOME (Long «Ast» (Short «Arith»)))
                                                    [Con (SOME (Long «Ast» (Short «Sub»))) [];
                                                     Con (SOME (Long «Ast» (Short «Intt»))) []];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                                       [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                                     Con (SOME (Short «::»))
                                                       [Con (SOME (Long «Ast» (Short «Ident»)))
                                                          [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]];
                                                        Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «Ast» (Short «Con»)))
                                           [Con (SOME (Short «Some»))
                                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «[]»)]];
                                            Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Long «Ast» (Short «App»)))
                   [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Ident»)))
                         [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «nat_to_string»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «Ident»)))
                            [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «i»)]]; Con (SOME (Short «[]»)) []]]]]]]) ⇒
     refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def cml_int_to_string_dlet_v : v := (HOL.Aux.specPick fun x => DEC_TYPE cml_int_to_string_dlet x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env dafny_to_cakemlProg_env_10 init_env)
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Lit (StrLit (implode (lit "int_to_string")))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                [Lit (StrLit (implode (lit "i"))),
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Compare")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lt")))))
                                    []],
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                                []],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Ident")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Short")))))
                                    [Lit (StrLit (implode (lit "i")))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lit")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intlit")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat")))))
                            [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [Lit (StrLit (implode (lit "::")))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lit")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Strlit")))))
                                            [Lit (StrLit (implode (lit "-")))]],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Con")))))
                                            [Con (some («namespace».Short (implode (lit "Some"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Short")))))
                                                    [Lit (StrLit (implode (lit "::")))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "App")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Opapp")))))
                                                        [],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Ident")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Short")))))
                                                                [Lit (StrLit (implode (lit "nat_to_string")))]],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "App")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Arith")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Sub")))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Intt")))))
                                                                        []],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long (implode (lit "Ast"))
                                                                            («namespace».Short
                                                                              (implode (lit "Lit")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Intlit")))))
                                                                            [Lit (IntLit (int_of_num 0))]],
                                                                      Con
                                                                        (some
                                                                          («namespace».Short (implode (lit "::"))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long (implode (lit "Ast"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Ident")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "Ast"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Short")))))
                                                                                [Lit (StrLit (implode (lit "i")))]],
                                                                          Con
                                                                            (some
                                                                              («namespace».Short
                                                                                (implode (lit "[]"))))
                                                                            []]]],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Con")))))
                                                        [Con (some («namespace».Short (implode (lit "Some"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Short")))))
                                                                [Lit (StrLit (implode (lit "[]")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                            [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Ident")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Short")))))
                                    [Lit (StrLit (implode (lit "nat_to_string")))]],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ident")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [Lit (StrLit (implode (lit "i")))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [Lit (StrLit (implode (lit "int_to_string")))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Lit (StrLit (implode (lit "i"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Compare")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lt")))))
                                      []],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Intt")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Lit (StrLit (implode (lit "i")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Intlit")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Con")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Lit (StrLit (implode (lit "::")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lit")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Strlit")))))
                                              [Lit (StrLit (implode (lit "-")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Con")))))
                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [Lit (StrLit (implode (lit "::")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "App")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Opapp")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Ident")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Short")))))
                                                                  [Lit (StrLit (implode (lit "nat_to_string")))]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "App")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short
                                                                            (implode (lit "Arith")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Sub")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Intt")))))
                                                                          []],
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "::"))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Lit")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Intlit")))))
                                                                              [Lit (IntLit (int_of_num 0))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Ident")))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Long
                                                                                      (implode (lit "Ast"))
                                                                                      («namespace».Short
                                                                                        (implode (lit "Short")))))
                                                                                  [Lit (StrLit (implode (lit "i")))]],
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]],
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Con")))))
                                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Short")))))
                                                                  [Lit (StrLit (implode (lit "[]")))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Lit (StrLit (implode (lit "nat_to_string")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Lit (StrLit (implode (lit "i")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]) →
          refs' = [])).val

/- HOL4: dafny_to_cakemlProg_env_11 = write «cml_int_to_string_dlet» cml_int_to_string_dlet_v dafny_to_cakemlProg_env_10 -/
def dafny_to_cakemlProg_env_11 : sem_env v :=
  write (implode (lit "cml_int_to_string_dlet")) cml_int_to_string_dlet_v dafny_to_cakemlProg_env_10

/- HOL4: funs_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_11 init_env)
    [(«funs»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Fun»)))
               [Var (Short «v2»); App Opapp [App Opapp [Var (Short «funs»); Var (Short «v1»)]; Var (Short «v3»)]])]))]
    «funs» -/
def funs_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_11 init_env)
    [(implode (lit "funs"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "funs"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v3")))]])]))]
    (implode (lit "funs"))

/- HOL4: dafny_to_cakemlProg_env_12 = write «funs» funs_v dafny_to_cakemlProg_env_11 -/
def dafny_to_cakemlProg_env_12 : sem_env v := write (implode (lit "funs")) funs_v dafny_to_cakemlProg_env_11

/- HOL4: cml_new_refs_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_12 init_env)
    [(«cml_new_refs»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Var (Short «v2»)];
                Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opref»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                      Con (SOME (Short «[]»)) []]];
                App Opapp [App Opapp [Var (Short «cml_new_refs»); Var (Short «v1»)]; Var (Short «v3»)]])]))]
    «cml_new_refs» -/
def cml_new_refs_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_12 init_env)
    [(implode (lit "cml_new_refs"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v2")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Intlit")))))
                                  [Lit (IntLit (int_of_num 0))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "cml_new_refs"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v3")))]])]))]
    (implode (lit "cml_new_refs"))

/- HOL4: dafny_to_cakemlProg_env_13 = write «cml_new_refs» cml_new_refs_v dafny_to_cakemlProg_env_12 -/
def dafny_to_cakemlProg_env_13 : sem_env v :=
  write (implode (lit "cml_new_refs")) cml_new_refs_v dafny_to_cakemlProg_env_12

/- HOL4: cml_fun_v =
  Closure (merge_env dafny_to_cakemlProg_env_13 init_env) «v4»
    (Fun «v3»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],Tuple [Lit (StrLit «»); Var (Short «v3»)]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            Tuple [Var (Short «v2»); App Opapp [App Opapp [Var (Short «funs»); Var (Short «v1»)]; Var (Short «v3»)]])])) -/
def cml_fun_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_13 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con none [Lit (StrLit (implode [])), Ident («namespace».Short (implode (lit "v3")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con none
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "funs"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v3")))]])]))

/- HOL4: dafny_to_cakemlProg_env_14 = write «cml_fun» cml_fun_v dafny_to_cakemlProg_env_13 -/
def dafny_to_cakemlProg_env_14 : sem_env v :=
  write (implode (lit "cml_fun")) cml_fun_v dafny_to_cakemlProg_env_13

/- HOL4: cml_tup_vname_v =
  Closure (merge_env dafny_to_cakemlProg_env_14 init_env) «v1»
    (App Opapp
       [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit « »)];
        App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]) -/
def cml_tup_vname_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_14 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
            Lit (StrLit (implode (lit " ")))],
        App Opapp
          [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: dafny_to_cakemlProg_env_15 = write «cml_tup_vname» cml_tup_vname_v dafny_to_cakemlProg_env_14 -/
def dafny_to_cakemlProg_env_15 : sem_env v :=
  write (implode (lit "cml_tup_vname")) cml_tup_vname_v dafny_to_cakemlProg_env_14

/- HOL4: stuple_v =
  Closure (merge_env dafny_to_cakemlProg_env_15 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «[]»)) [],
         Con (SOME (Long «Ast» (Short «Con»))) [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Con»)))
               [Con (SOME (Short «None»)) [];
                Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])]) -/
def stuple_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_15 init_env) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Con (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Con (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v4"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]]])])])

/- HOL4: dafny_to_cakemlProg_env_16 = write «stuple» stuple_v dafny_to_cakemlProg_env_15 -/
def dafny_to_cakemlProg_env_16 : sem_env v :=
  write (implode (lit "stuple")) stuple_v dafny_to_cakemlProg_env_15

/- HOL4: pstuple_v =
  Closure (merge_env dafny_to_cakemlProg_env_16 init_env) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «[]»)) [],
         Con (SOME (Long «Ast» (Short «Pcon»))) [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Pcon»)))
               [Con (SOME (Short «None»)) [];
                Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])]) -/
def pstuple_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_16 init_env) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
            [Con (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Con (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v4"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]]])])])

/- HOL4: dafny_to_cakemlProg_env_17 = write «pstuple» pstuple_v dafny_to_cakemlProg_env_16 -/
def dafny_to_cakemlProg_env_17 : sem_env v :=
  write (implode (lit "pstuple")) pstuple_v dafny_to_cakemlProg_env_16

/- HOL4: cml_tup_case_v =
  Closure (merge_env dafny_to_cakemlProg_env_17 init_env) «v5»
    (Fun «v4»
       (Fun «v3»
          (Let (SOME «v1»)
             (App Opapp
                [App Opapp
                   [Var (Long «List» (Short «genlist»));
                    Fun «v2»
                      (Con (SOME (Long «Ast» (Short «Pvar»)))
                         [App Opapp [Var (Short «cml_tup_vname»); Var (Short «v2»)]])]; Var (Short «v5»)])
             (Con (SOME (Long «Ast» (Short «Mat»)))
                [Var (Short «v4»);
                 Con (SOME (Short «::»))
                   [Tuple [App Opapp [Var (Short «pstuple»); Var (Short «v1»)]; Var (Short «v3»)];
                    Con (SOME (Short «[]»)) []]])))) -/
def cml_tup_case_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_17 init_env) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v3"))
        (Let (some (implode (lit "v1")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                  Fun (implode (lit "v2"))
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "cml_tup_vname"))),
                            Ident («namespace».Short (implode (lit "v2")))]])],
              Ident («namespace».Short (implode (lit "v5")))])
          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Ident («namespace».Short (implode (lit "v4"))),
              Con (some («namespace».Short (implode (lit "::"))))
                [Con none
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "pstuple"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v3")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]))))

/- HOL4: dafny_to_cakemlProg_env_18 = write «cml_tup_case» cml_tup_case_v dafny_to_cakemlProg_env_17 -/
def dafny_to_cakemlProg_env_18 : sem_env v :=
  write (implode (lit "cml_tup_case")) cml_tup_case_v dafny_to_cakemlProg_env_17

/- HOL4: cml_tup_select_v =
  Closure (merge_env dafny_to_cakemlProg_env_18 init_env) «v3»
    (Fun «v1»
       (Fun «v2»
          (App Opapp
             [App Opapp [App Opapp [Var (Short «cml_tup_case»); Var (Short «v3»)]; Var (Short «v1»)];
              Con (SOME (Long «Ast» (Short «Ident»)))
                [Con (SOME (Long «Ast» (Short «Short»))) [App Opapp [Var (Short «cml_tup_vname»); Var (Short «v2»)]]]]))) -/
def cml_tup_select_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_18 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "cml_tup_case"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "cml_tup_vname"))),
                        Ident («namespace».Short (implode (lit "v2")))]]]])))

/- HOL4: dafny_to_cakemlProg_env_19 = write «cml_tup_select» cml_tup_select_v dafny_to_cakemlProg_env_18 -/
def dafny_to_cakemlProg_env_19 : sem_env v :=
  write (implode (lit "cml_tup_select")) cml_tup_select_v dafny_to_cakemlProg_env_18

/- HOL4: cml_alloc_arr_v =
  Closure (merge_env dafny_to_cakemlProg_env_19 init_env) «v3»
    (Fun «v2»
       (Let (SOME «v1») (Lit (StrLit « len»))
          (Con (SOME (Long «Ast» (Short «Let»)))
             [Con (SOME (Short «Some»)) [Var (Short «v1»)]; Var (Short «v3»);
              Con (SOME (Long «Ast» (Short «Con»)))
                [Con (SOME (Short «None»)) [];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «App»)))
                         [Con (SOME (Long «Ast» (Short «Aalloc»))) [];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Ident»)))
                               [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]];
                             Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]];
                       Con (SOME (Short «[]»)) []]]]]))) -/
def cml_alloc_arr_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_19 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Let (some (implode (lit "v1"))) (Lit (StrLit (implode (lit " len"))))
        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
          [Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v1")))],
            Ident («namespace».Short (implode (lit "v3"))),
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
              [Con (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Ident («namespace».Short (implode (lit "v1")))]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Ident («namespace».Short (implode (lit "v1")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: dafny_to_cakemlProg_env_20 = write «cml_alloc_arr» cml_alloc_arr_v dafny_to_cakemlProg_env_19 -/
def dafny_to_cakemlProg_env_20 : sem_env v :=
  write (implode (lit "cml_alloc_arr")) cml_alloc_arr_v dafny_to_cakemlProg_env_19

/- HOL4: cml_get_arr_dim_v =
  Closure (merge_env dafny_to_cakemlProg_env_20 init_env) «v1»
    (App Opapp [App Opapp [App Opapp [Var (Short «cml_tup_select»); Lit (IntLit 2)]; Var (Short «v1»)]; Lit (IntLit 0)]) -/
def cml_get_arr_dim_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_20 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "cml_tup_select"))), Lit (IntLit (int_of_num 2))],
            Ident («namespace».Short (implode (lit "v1")))],
        Lit (IntLit (int_of_num 0))])

/- HOL4: dafny_to_cakemlProg_env_21 = write «cml_get_arr_dim» cml_get_arr_dim_v dafny_to_cakemlProg_env_20 -/
def dafny_to_cakemlProg_env_21 : sem_env v :=
  write (implode (lit "cml_get_arr_dim")) cml_get_arr_dim_v dafny_to_cakemlProg_env_20

/- HOL4: cml_get_arr_data_v =
  Closure (merge_env dafny_to_cakemlProg_env_21 init_env) «v1»
    (App Opapp [App Opapp [App Opapp [Var (Short «cml_tup_select»); Lit (IntLit 2)]; Var (Short «v1»)]; Lit (IntLit 1)]) -/
def cml_get_arr_data_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_21 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [App Opapp [Ident («namespace».Short (implode (lit "cml_tup_select"))), Lit (IntLit (int_of_num 2))],
            Ident («namespace».Short (implode (lit "v1")))],
        Lit (IntLit (int_of_num 1))])

/- HOL4: dafny_to_cakemlProg_env_22 = write «cml_get_arr_data» cml_get_arr_data_v dafny_to_cakemlProg_env_21 -/
def dafny_to_cakemlProg_env_22 : sem_env v :=
  write (implode (lit "cml_get_arr_data")) cml_get_arr_data_v dafny_to_cakemlProg_env_21

/- HOL4: apps_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_22 init_env)
    [(«apps»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «apps»);
                   Con (SOME (Long «Ast» (Short «App»)))
                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                      Con (SOME (Short «::»))
                        [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]];
                Var (Short «v1»)])]))] «apps» -/
def apps_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_22 init_env)
    [(implode (lit "apps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "apps"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "apps"))

/- HOL4: dafny_to_cakemlProg_env_23 = write «apps» apps_v dafny_to_cakemlProg_env_22 -/
def dafny_to_cakemlProg_env_23 : sem_env v := write (implode (lit "apps")) apps_v dafny_to_cakemlProg_env_22

/- HOL4: cml_apps_v =
  Closure (merge_env dafny_to_cakemlProg_env_23 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],
            Con (SOME (Long «Ast» (Short «App»)))
              [Con (SOME (Long «Ast» (Short «Opapp»))) [];
               Con (SOME (Short «::»))
                 [Var (Short «v3»);
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Con»))) [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []];
                     Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [Var (Short «apps»); Var (Short «v3»)];
               Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])) -/
def cml_apps_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_23 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "apps"))), Ident («namespace».Short (implode (lit "v3")))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: dafny_to_cakemlProg_env_24 = write «cml_apps» cml_apps_v dafny_to_cakemlProg_env_23 -/
def dafny_to_cakemlProg_env_24 : sem_env v :=
  write (implode (lit "cml_apps")) cml_apps_v dafny_to_cakemlProg_env_23

/- HOL4: cml_lets_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_24 init_env)
    [(«cml_lets»,«v10»,
      Fun «v11»
        (Fun «v12»
           (Mat (Tuple [Var (Short «v11»); Var (Short «v12»)])
              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],
                    Mat (Var (Short «v10»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Var (Short «v8»)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «Inl»)) [Lit (StrLit «cml_lets: Length mismatch»)])]);
                   (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                    Mat (Var (Short «v10»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inl»)) [Lit (StrLit «cml_lets: Length mismatch»)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                        App Opapp
                          [App Opapp
                             [Var (Short «bind»);
                              App Opapp
                                [App Opapp [App Opapp [Var (Short «cml_lets»); Var (Short «v4»)]; Var (Short «v6»)];
                                 Var (Short «v8»)]];
                           Fun «v3»
                             (Con (SOME (Short «Inr»))
                                [Con (SOME (Long «Ast» (Short «Let»)))
                                   [Con (SOME (Short «Some»)) [Var (Short «v5»)]; Var (Short «v7»); Var (Short «v3»)]])])])])])))]
    «cml_lets» -/
def cml_lets_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_24 init_env)
    [(implode (lit "cml_lets"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Fun (implode (lit "v12"))
            (Mat
              (Con none
                [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v12")))])
              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v10"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Inr"))))
                                [Ident («namespace».Short (implode (lit "v8")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Lit (StrLit (implode (lit "cml_lets: Length mismatch")))])]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                        Mat (Ident («namespace».Short (implode (lit "v10"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Inl"))))
                                [Lit (StrLit (implode (lit "cml_lets: Length mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "bind"))),
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "cml_lets"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Ident («namespace».Short (implode (lit "v8")))]],
                                  Fun (implode (lit "v3"))
                                    (Con (some («namespace».Short (implode (lit "Inr"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Let")))))
                                          [Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v5")))],
                                            Ident («namespace».Short (implode (lit "v7"))),
                                            Ident («namespace».Short (implode (lit "v3")))]])])])])])))]
    (implode (lit "cml_lets"))

/- HOL4: dafny_to_cakemlProg_env_25 = write «cml_lets» cml_lets_v dafny_to_cakemlProg_env_24 -/
def dafny_to_cakemlProg_env_25 : sem_env v :=
  write (implode (lit "cml_lets")) cml_lets_v dafny_to_cakemlProg_env_24

/- HOL4: mk_id_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_25 init_env)
    [(«mk_id»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v4»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Long»)))
               [Var (Short «v2»); App Opapp [App Opapp [Var (Short «mk_id»); Var (Short «v1»)]; Var (Short «v4»)]])]))]
    «mk_id» -/
def mk_id_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_25 init_env)
    [(implode (lit "mk_id"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                  [Ident («namespace».Short (implode (lit "v4")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "mk_id"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "mk_id"))

/- HOL4: dafny_to_cakemlProg_env_26 = write «mk_id» mk_id_v dafny_to_cakemlProg_env_25 -/
def dafny_to_cakemlProg_env_26 : sem_env v := write (implode (lit "mk_id")) mk_id_v dafny_to_cakemlProg_env_25

/- HOL4: cml_fapp_v =
  Closure (merge_env dafny_to_cakemlProg_env_26 init_env) «v2»
    (Fun «v3»
       (Fun «v1»
          (App Opapp
             [App Opapp
                [Var (Short «cml_apps»);
                 Con (SOME (Long «Ast» (Short «Ident»)))
                   [App Opapp [App Opapp [Var (Short «mk_id»); Var (Short «v2»)]; Var (Short «v3»)]]]; Var (Short «v1»)]))) -/
def cml_fapp_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_26 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v1"))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "cml_apps"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "mk_id"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v3")))]]],
            Ident («namespace».Short (implode (lit "v1")))])))

/- HOL4: dafny_to_cakemlProg_env_27 = write «cml_fapp» cml_fapp_v dafny_to_cakemlProg_env_26 -/
def dafny_to_cakemlProg_env_27 : sem_env v :=
  write (implode (lit "cml_fapp")) cml_fapp_v dafny_to_cakemlProg_env_26

/- HOL4: cml_read_var_v =
  Closure (merge_env dafny_to_cakemlProg_env_27 init_env) «v1»
    (Con (SOME (Long «Ast» (Short «App»)))
       [Con (SOME (Long «Ast» (Short «Opderef»))) [];
        Con (SOME (Short «::»))
          [Con (SOME (Long «Ast» (Short «Ident»))) [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]];
           Con (SOME (Short «[]»)) []]]) -/
def cml_read_var_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_27 init_env) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef"))))) [],
        Con (some («namespace».Short (implode (lit "::"))))
          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                  [Ident («namespace».Short (implode (lit "v1")))]],
            Con (some («namespace».Short (implode (lit "[]")))) []]])

/- HOL4: dafny_to_cakemlProg_env_28 = write «cml_read_var» cml_read_var_v dafny_to_cakemlProg_env_27 -/
def dafny_to_cakemlProg_env_28 : sem_env v :=
  write (implode (lit "cml_read_var")) cml_read_var_v dafny_to_cakemlProg_env_27

/- HOL4: from_un_op_v =
  Closure (merge_env dafny_to_cakemlProg_env_28 init_env) «v2»
    (Fun «v1»
       (Con (SOME (Long «Ast» (Short «App»)))
          [Con (SOME (Long «Ast» (Short «Arith»)))
             [Con (SOME (Long «Ast» (Short «Not»))) []; Con (SOME (Long «Ast» (Short «Boolt»))) []];
           Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]])) -/
def from_un_op_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_28 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) []],
          Con (some («namespace».Short (implode (lit "::"))))
            [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "[]")))) []]]))

/- HOL4: dafny_to_cakemlProg_env_29 = write «from_un_op» from_un_op_v dafny_to_cakemlProg_env_28 -/
def dafny_to_cakemlProg_env_29 : sem_env v :=
  write (implode (lit "from_un_op")) from_un_op_v dafny_to_cakemlProg_env_28

/- HOL4: from_bin_op_v =
  Closure (merge_env dafny_to_cakemlProg_env_29 init_env) «v7»
    (Fun «v8»
       (Fun «v9»
          (Mat (Var (Short «v7»))
             [(Pcon (SOME (Short «Lt»)) [],
               Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Test»)))
                    [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                     Con (SOME (Long «Ast» (Short «Intt»))) []];
                  Con (SOME (Short «::»))
                    [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]);
              (Pcon (SOME (Short «Le»)) [],
               Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Test»)))
                    [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Leq»))) []];
                     Con (SOME (Long «Ast» (Short «Intt»))) []];
                  Con (SOME (Short «::»))
                    [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]);
              (Pcon (SOME (Short «Ge»)) [],
               Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Test»)))
                    [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Geq»))) []];
                     Con (SOME (Long «Ast» (Short «Intt»))) []];
                  Con (SOME (Short «::»))
                    [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]);
              (Pcon (SOME (Short «Eq»)) [],
               Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Equality»))) [];
                  Con (SOME (Short «::»))
                    [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]);
              (Pcon (SOME (Short «Neq»)) [],
               Let (SOME «v1») (Lit (StrLit « r»))
                 (Con (SOME (Long «Ast» (Short «Let»)))
                    [Con (SOME (Short «Some»)) [Var (Short «v1»)]; Var (Short «v9»);
                     Con (SOME (Long «Ast» (Short «If»)))
                       [Con (SOME (Long «Ast» (Short «App»)))
                          [Con (SOME (Long «Ast» (Short «Equality»))) [];
                           Con (SOME (Short «::»))
                             [Var (Short «v8»);
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                   [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]];
                                 Con (SOME (Short «[]»)) []]]];
                        Con (SOME (Long «Ast» (Short «Con»)))
                          [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «False»)]];
                           Con (SOME (Short «[]»)) []];
                        Con (SOME (Long «Ast» (Short «Con»)))
                          [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «True»)]];
                           Con (SOME (Short «[]»)) []]]]));
              (Pcon (SOME (Short «Sub»)) [],
               Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Arith»)))
                    [Con (SOME (Long «Ast» (Short «Sub»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                  Con (SOME (Short «::»))
                    [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]);
              (Pcon (SOME (Short «Add»)) [],
               Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Arith»)))
                    [Con (SOME (Long «Ast» (Short «Add»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                  Con (SOME (Short «::»))
                    [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]);
              (Pcon (SOME (Short «Mul»)) [],
               Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Arith»)))
                    [Con (SOME (Long «Ast» (Short «Mul»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                  Con (SOME (Short «::»))
                    [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]]);
              (Pcon (SOME (Short «And»)) [],
               Con (SOME (Long «Ast» (Short «Log»)))
                 [Con (SOME (Long «Ast» (Short «Andalso»))) []; Var (Short «v8»); Var (Short «v9»)]);
              (Pcon (SOME (Short «Or»)) [],
               Con (SOME (Long «Ast» (Short «Log»)))
                 [Con (SOME (Long «Ast» (Short «Orelse»))) []; Var (Short «v8»); Var (Short «v9»)]);
              (Pcon (SOME (Short «Imp»)) [],
               Con (SOME (Long «Ast» (Short «If»)))
                 [Var (Short «v8»); Var (Short «v9»);
                  Con (SOME (Long «Ast» (Short «Con»)))
                    [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «True»)]];
                     Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Short «Div_1»)) [],
               Let (SOME «v3») (Lit (StrLit « r»))
                 (Let (SOME «v2»)
                    (Con (SOME (Long «Ast» (Short «App»)))
                       [Con (SOME (Long «Ast» (Short «Arith»)))
                          [Con (SOME (Long «Ast» (Short «Sub»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Ast» (Short «Lit»)))
                             [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v3»)]];
                              Con (SOME (Short «[]»)) []]]])
                    (Con (SOME (Long «Ast» (Short «Let»)))
                       [Con (SOME (Short «Some»)) [Var (Short «v3»)]; Var (Short «v9»);
                        Con (SOME (Long «Ast» (Short «If»)))
                          [Con (SOME (Long «Ast» (Short «App»)))
                             [Con (SOME (Long «Ast» (Short «Test»)))
                                [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                                 Con (SOME (Long «Ast» (Short «Intt»))) []];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                   [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                      [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v3»)]];
                                    Con (SOME (Short «[]»)) []]]];
                           Con (SOME (Long «Ast» (Short «App»)))
                             [Con (SOME (Long «Ast» (Short «Arith»)))
                                [Con (SOME (Long «Ast» (Short «Div_1»)))
                                   [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                 Con (SOME (Long «Ast» (Short «Intt»))) []];
                              Con (SOME (Short «::»))
                                [Var (Short «v8»);
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                      [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v3»)]];
                                    Con (SOME (Short «[]»)) []]]];
                           Con (SOME (Long «Ast» (Short «App»)))
                             [Con (SOME (Long «Ast» (Short «Arith»)))
                                [Con (SOME (Long «Ast» (Short «Sub»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                   [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «App»)))
                                      [Con (SOME (Long «Ast» (Short «Arith»)))
                                         [Con (SOME (Long «Ast» (Short «Div_1»)))
                                            [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                          Con (SOME (Long «Ast» (Short «Intt»))) []];
                                       Con (SOME (Short «::»))
                                         [Var (Short «v8»);
                                          Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]];
                                    Con (SOME (Short «[]»)) []]]]]])));
              (Pcon (SOME (Short «Mod»)) [],
               Let (SOME «v6») (Lit (StrLit « r»))
                 (Let (SOME «v5»)
                    (Con (SOME (Long «Ast» (Short «App»)))
                       [Con (SOME (Long «Ast» (Short «Arith»)))
                          [Con (SOME (Long «Ast» (Short «Sub»))) []; Con (SOME (Long «Ast» (Short «Intt»))) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Ast» (Short «Lit»)))
                             [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v6»)]];
                              Con (SOME (Short «[]»)) []]]])
                    (Let (SOME «v4»)
                       (Con (SOME (Long «Ast» (Short «If»)))
                          [Con (SOME (Long «Ast» (Short «App»)))
                             [Con (SOME (Long «Ast» (Short «Test»)))
                                [Con (SOME (Long «Ast» (Short «Compare»))) [Con (SOME (Long «Ast» (Short «Lt»))) []];
                                 Con (SOME (Long «Ast» (Short «Intt»))) []];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Ident»)))
                                   [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v6»)]];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «Lit»)))
                                      [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                    Con (SOME (Short «[]»)) []]]]; Var (Short «v5»);
                           Con (SOME (Long «Ast» (Short «Ident»)))
                             [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v6»)]]])
                       (Con (SOME (Long «Ast» (Short «Let»)))
                          [Con (SOME (Short «Some»)) [Var (Short «v6»)]; Var (Short «v9»);
                           Con (SOME (Long «Ast» (Short «App»)))
                             [Con (SOME (Long «Ast» (Short «Arith»)))
                                [Con (SOME (Long «Ast» (Short «Mod»))) [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                 Con (SOME (Long «Ast» (Short «Intt»))) []];
                              Con (SOME (Short «::»))
                                [Var (Short «v8»);
                                 Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]]))))]))) -/
def from_bin_op_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_29 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "Lt")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt")))))
                            []],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "Le")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Leq")))))
                            []],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "Ge")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Geq")))))
                            []],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "Eq")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality"))))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "Neq")))) [],
              Let (some (implode (lit "v1"))) (Lit (StrLit (implode (lit " r"))))
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v1")))],
                    Ident («namespace».Short (implode (lit "v9"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v8"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Ident («namespace».Short (implode (lit "v1")))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [Lit (StrLit (implode (lit "False")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [Lit (StrLit (implode (lit "True")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]])),
            (Pcon (some («namespace».Short (implode (lit "Sub")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "Add")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "Mul")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v9"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon (some («namespace».Short (implode (lit "And")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Andalso"))))) [],
                  Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v9")))]),
            (Pcon (some («namespace».Short (implode (lit "Or")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Orelse"))))) [],
                  Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v9")))]),
            (Pcon (some («namespace».Short (implode (lit "Imp")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v9"))),
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Con (some («namespace».Short (implode (lit "Some"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                            [Lit (StrLit (implode (lit "True")))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Div_1")))) [],
              Let (some (implode (lit "v3"))) (Lit (StrLit (implode (lit " r"))))
                (Let (some (implode (lit "v2")))
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub")))))
                            [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Short")))))
                                    [Ident («namespace».Short (implode (lit "v3")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Con (some («namespace».Short (implode (lit "Some"))))
                        [Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v9"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Compare")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lt")))))
                                        []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Intt")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lit")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intlit")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Ident («namespace».Short (implode (lit "v3")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Div_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Rounddown")))))
                                        []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Intt")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v8"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Ident («namespace».Short (implode (lit "v3")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Sub")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Intt")))))
                                    []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lit")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intlit")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Arith")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Div_1")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Rounddown")))))
                                                    []],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Intt")))))
                                                []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v8"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))),
            (Pcon (some («namespace».Short (implode (lit "Mod")))) [],
              Let (some (implode (lit "v6"))) (Lit (StrLit (implode (lit " r"))))
                (Let (some (implode (lit "v5")))
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub")))))
                            [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                                [Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Short")))))
                                    [Ident («namespace».Short (implode (lit "v6")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])
                  (Let (some (implode (lit "v4")))
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Compare")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lt")))))
                                      []],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Ident («namespace».Short (implode (lit "v6")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Intlit")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Ident («namespace».Short (implode (lit "v5"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Ident («namespace».Short (implode (lit "v6")))]]])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                      [Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v9"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Rounddown")))))
                                      []],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v8"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]))))])))

/- HOL4: dafny_to_cakemlProg_env_30 = write «from_bin_op» from_bin_op_v dafny_to_cakemlProg_env_29 -/
def dafny_to_cakemlProg_env_30 : sem_env v :=
  write (implode (lit "from_bin_op")) from_bin_op_v dafny_to_cakemlProg_env_29

/- HOL4: from_lit_1_v =
  Closure (merge_env dafny_to_cakemlProg_env_30 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Booll»)) [Pvar «v1»],
         If (Var (Short «v1»))
           (Con (SOME (Long «Ast» (Short «Con»)))
              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «True»)]];
               Con (SOME (Short «[]»)) []])
           (Con (SOME (Long «Ast» (Short «Con»)))
              [Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «False»)]];
               Con (SOME (Short «[]»)) []]));
        (Pcon (SOME (Short «Intl»)) [Pvar «v2»],
         Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Intlit»))) [Var (Short «v2»)]]);
        (Pcon (SOME (Short «Strl»)) [Pvar «v3»],
         Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Strlit»))) [Var (Short «v3»)]])]) -/
def from_lit_1_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_30 init_env) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Booll")))) [Pvar (implode (lit "v1"))],
          If (Ident («namespace».Short (implode (lit "v1"))))
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
              [Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                      [Lit (StrLit (implode (lit "True")))]],
                Con (some («namespace».Short (implode (lit "[]")))) []])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
              [Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                      [Lit (StrLit (implode (lit "False")))]],
                Con (some («namespace».Short (implode (lit "[]")))) []])),
        (Pcon (some («namespace».Short (implode (lit "Intl")))) [Pvar (implode (lit "v2"))],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                [Ident («namespace».Short (implode (lit "v2")))]]),
        (Pcon (some («namespace».Short (implode (lit "Strl")))) [Pvar (implode (lit "v3"))],
          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                [Ident («namespace».Short (implode (lit "v3")))]])])

/- HOL4: dafny_to_cakemlProg_env_31 = write «from_lit_1» from_lit_1_v dafny_to_cakemlProg_env_30 -/
def dafny_to_cakemlProg_env_31 : sem_env v :=
  write (implode (lit "from_lit_1")) from_lit_1_v dafny_to_cakemlProg_env_30

/- HOL4: gen_arg_names_v =
  Closure (merge_env dafny_to_cakemlProg_env_31 init_env) «v2»
    (App Opapp
       [App Opapp
          [Var (Long «List» (Short «genlist»));
           Fun «v1»
             (App Opapp
                [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «a»)];
                 App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]])];
        App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]]) -/
def gen_arg_names_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_31 init_env) (implode (lit "v2"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
            Fun (implode (lit "v1"))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                      Lit (StrLit (implode (lit "a")))],
                  App Opapp
                    [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                      Ident («namespace».Short (implode (lit "v1")))]])],
        App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
            Ident («namespace».Short (implode (lit "v2")))]])

/- HOL4: dafny_to_cakemlProg_env_32 = write «gen_arg_names» gen_arg_names_v dafny_to_cakemlProg_env_31 -/
def dafny_to_cakemlProg_env_32 : sem_env v :=
  write (implode (lit "gen_arg_names")) gen_arg_names_v dafny_to_cakemlProg_env_31

/- HOL4: from_exp_1_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_32 init_env)
    [(«from_exp_1»,«v39»,
      Mat (Var (Short «v39»))
        [(Pcon (SOME (Short «Lit»)) [Pvar «v1»],
          Con (SOME (Short «Inr»)) [App Opapp [Var (Short «from_lit_1»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Var»)) [Pvar «v2»],
          Con (SOME (Short «Inr»)) [App Opapp [Var (Short «cml_read_var»); Var (Short «v2»)]]);
         (Pcon (SOME (Short «Exp_if»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v8»)]];
             Fun «v5»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v7»)]];
                   Fun «v4»
                     (App Opapp
                        [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v6»)]];
                         Fun «v3»
                           (Con (SOME (Short «Inr»))
                              [Con (SOME (Long «Ast» (Short «If»)))
                                 [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»)]])])])]);
         (Pcon (SOME (Short «Unop»)) [Pvar «v11»; Pvar «v10»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v10»)]];
             Fun «v9»
               (Con (SOME (Short «Inr»))
                  [App Opapp [App Opapp [Var (Short «from_un_op»); Var (Short «v11»)]; Var (Short «v9»)]])]);
         (Pcon (SOME (Short «Binop»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v16»)]];
             Fun «v14»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v15»)]];
                   Fun «v13»
                     (Let (SOME «v12») (Lit (StrLit « l»))
                        (Con (SOME (Short «Inr»))
                           [Con (SOME (Long «Ast» (Short «Let»)))
                              [Con (SOME (Short «Some»)) [Var (Short «v12»)]; Var (Short «v14»);
                               App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «from_bin_op»); Var (Short «v17»)];
                                     Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v12»)]]];
                                  Var (Short «v13»)]]]))])]);
         (Pcon (SOME (Short «Arrlen»)) [Pvar «v19»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v19»)]];
             Fun «v18» (Con (SOME (Short «Inr»)) [App Opapp [Var (Short «cml_get_arr_dim»); Var (Short «v18»)]])]);
         (Pcon (SOME (Short «Arrsel»)) [Pvar «v24»; Pvar «v23»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v24»)]];
             Fun «v22»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v23»)]];
                   Fun «v21»
                     (Let (SOME «v20») (Lit (StrLit « arr»))
                        (Con (SOME (Short «Inr»))
                           [Con (SOME (Long «Ast» (Short «Let»)))
                              [Con (SOME (Short «Some»)) [Var (Short «v20»)]; Var (Short «v22»);
                               Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Asub»))) [];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [Var (Short «cml_get_arr_data»);
                                        Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v20»)]]];
                                     Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]]]]]))])]);
         (Pcon (SOME (Short «Funcall»)) [Pvar «v27»; Pvar «v26»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_from_exp»); Var (Short «v26»)]];
             Fun «v25»
               (Con (SOME (Short «Inr»))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «cml_fapp»); Con (SOME (Short «[]»)) []];
                         App Opapp
                           [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «dfy_»)]; Var (Short «v27»)]];
                      App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v25»)]]])]);
         (Pcon (SOME (Short «Forall»)) [Pvar «v29»; Pvar «v28»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Old»)) [Pvar «v30»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Oldheap»)) [Pvar «v31»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Let»)) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Forallheap»)) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Prev»)) [Pvar «v36»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Prevheap»)) [Pvar «v37»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Setprev»)) [Pvar «v38»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)])]);
     («map_from_exp»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v4»)]];
             Fun «v2»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_from_exp»); Var (Short «v3»)]];
                   Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])])]
    «from_exp_1» -/
def from_exp_1_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_32 init_env)
    [(implode (lit "from_exp_1"), implode (lit "v39"),
        Mat (Ident («namespace».Short (implode (lit "v39"))))
          [(Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "from_lit_1"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Short (implode (lit "Var")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "cml_read_var"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Short (implode (lit "Exp_if"))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v8")))]],
                  Fun (implode (lit "v5"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                Ident («namespace».Short (implode (lit "v7")))]],
                        Fun (implode (lit "v4"))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                      Ident («namespace».Short (implode (lit "v6")))]],
                              Fun (implode (lit "v3"))
                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v3")))]])])])]),
            (Pcon (some («namespace».Short (implode (lit "Unop"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v10")))]],
                  Fun (implode (lit "v9"))
                    (Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "from_un_op"))),
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v9")))]])]),
            (Pcon (some («namespace».Short (implode (lit "Binop"))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v16")))]],
                  Fun (implode (lit "v14"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                Ident («namespace».Short (implode (lit "v15")))]],
                        Fun (implode (lit "v13"))
                          (Let (some (implode (lit "v12"))) (Lit (StrLit (implode (lit " l"))))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v14"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "from_bin_op"))),
                                                Ident («namespace».Short (implode (lit "v17")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [Ident («namespace».Short (implode (lit "v12")))]]],
                                        Ident («namespace».Short (implode (lit "v13")))]]]))])]),
            (Pcon (some («namespace».Short (implode (lit "Arrlen")))) [Pvar (implode (lit "v19"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v19")))]],
                  Fun (implode (lit "v18"))
                    (Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "cml_get_arr_dim"))),
                            Ident («namespace».Short (implode (lit "v18")))]])]),
            (Pcon (some («namespace».Short (implode (lit "Arrsel"))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v24")))]],
                  Fun (implode (lit "v22"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                Ident («namespace».Short (implode (lit "v23")))]],
                        Fun (implode (lit "v21"))
                          (Let (some (implode (lit "v20"))) (Lit (StrLit (implode (lit " arr"))))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v20")))],
                                    Ident («namespace».Short (implode (lit "v22"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Asub")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "cml_get_arr_data"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [Ident («namespace».Short (implode (lit "v20")))]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v21"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))])]),
            (Pcon (some («namespace».Short (implode (lit "Funcall"))))
                [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "map_from_exp"))),
                          Ident («namespace».Short (implode (lit "v26")))]],
                  Fun (implode (lit "v25"))
                    (Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "cml_fapp"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        Lit (StrLit (implode (lit "dfy_")))],
                                    Ident («namespace».Short (implode (lit "v27")))]],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                Ident («namespace».Short (implode (lit "v25")))]]])]),
            (Pcon (some («namespace».Short (implode (lit "Forall"))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Old")))) [Pvar (implode (lit "v30"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Oldheap")))) [Pvar (implode (lit "v31"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Let"))))
                [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Forallheap"))))
                [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Prev")))) [Pvar (implode (lit "v36"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Prevheap")))) [Pvar (implode (lit "v37"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Setprev")))) [Pvar (implode (lit "v38"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))])]),
      (implode (lit "map_from_exp"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v4")))]],
                  Fun (implode (lit "v2"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "map_from_exp"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Fun (implode (lit "v1"))
                          (Con (some («namespace».Short (implode (lit "Inr"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])])])])]
    (implode (lit "from_exp_1"))

/- HOL4: map_from_exp_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_32 init_env)
    [(«from_exp_1»,«v39»,
      Mat (Var (Short «v39»))
        [(Pcon (SOME (Short «Lit»)) [Pvar «v1»],
          Con (SOME (Short «Inr»)) [App Opapp [Var (Short «from_lit_1»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Var»)) [Pvar «v2»],
          Con (SOME (Short «Inr»)) [App Opapp [Var (Short «cml_read_var»); Var (Short «v2»)]]);
         (Pcon (SOME (Short «Exp_if»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v8»)]];
             Fun «v5»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v7»)]];
                   Fun «v4»
                     (App Opapp
                        [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v6»)]];
                         Fun «v3»
                           (Con (SOME (Short «Inr»))
                              [Con (SOME (Long «Ast» (Short «If»)))
                                 [Var (Short «v5»); Var (Short «v4»); Var (Short «v3»)]])])])]);
         (Pcon (SOME (Short «Unop»)) [Pvar «v11»; Pvar «v10»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v10»)]];
             Fun «v9»
               (Con (SOME (Short «Inr»))
                  [App Opapp [App Opapp [Var (Short «from_un_op»); Var (Short «v11»)]; Var (Short «v9»)]])]);
         (Pcon (SOME (Short «Binop»)) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v16»)]];
             Fun «v14»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v15»)]];
                   Fun «v13»
                     (Let (SOME «v12») (Lit (StrLit « l»))
                        (Con (SOME (Short «Inr»))
                           [Con (SOME (Long «Ast» (Short «Let»)))
                              [Con (SOME (Short «Some»)) [Var (Short «v12»)]; Var (Short «v14»);
                               App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «from_bin_op»); Var (Short «v17»)];
                                     Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v12»)]]];
                                  Var (Short «v13»)]]]))])]);
         (Pcon (SOME (Short «Arrlen»)) [Pvar «v19»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v19»)]];
             Fun «v18» (Con (SOME (Short «Inr»)) [App Opapp [Var (Short «cml_get_arr_dim»); Var (Short «v18»)]])]);
         (Pcon (SOME (Short «Arrsel»)) [Pvar «v24»; Pvar «v23»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v24»)]];
             Fun «v22»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v23»)]];
                   Fun «v21»
                     (Let (SOME «v20») (Lit (StrLit « arr»))
                        (Con (SOME (Short «Inr»))
                           [Con (SOME (Long «Ast» (Short «Let»)))
                              [Con (SOME (Short «Some»)) [Var (Short «v20»)]; Var (Short «v22»);
                               Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Asub»))) [];
                                  Con (SOME (Short «::»))
                                    [App Opapp
                                       [Var (Short «cml_get_arr_data»);
                                        Con (SOME (Long «Ast» (Short «Ident»)))
                                          [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v20»)]]];
                                     Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]]]]]))])]);
         (Pcon (SOME (Short «Funcall»)) [Pvar «v27»; Pvar «v26»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_from_exp»); Var (Short «v26»)]];
             Fun «v25»
               (Con (SOME (Short «Inr»))
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «cml_fapp»); Con (SOME (Short «[]»)) []];
                         App Opapp
                           [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «dfy_»)]; Var (Short «v27»)]];
                      App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v25»)]]])]);
         (Pcon (SOME (Short «Forall»)) [Pvar «v29»; Pvar «v28»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Old»)) [Pvar «v30»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Oldheap»)) [Pvar «v31»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Let»)) [Pvar «v33»; Pvar «v32»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Forallheap»)) [Pvar «v35»; Pvar «v34»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Prev»)) [Pvar «v36»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Prevheap»)) [Pvar «v37»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)]);
         (Pcon (SOME (Short «Setprev»)) [Pvar «v38»],
          Con (SOME (Short «Inl»)) [Lit (StrLit «from_exp: Unsupported expression»)])]);
     («map_from_exp»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          App Opapp
            [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v4»)]];
             Fun «v2»
               (App Opapp
                  [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_from_exp»); Var (Short «v3»)]];
                   Fun «v1» (Con (SOME (Short «Inr»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])])]
    «map_from_exp» -/
def map_from_exp_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_32 init_env)
    [(implode (lit "from_exp_1"), implode (lit "v39"),
        Mat (Ident («namespace».Short (implode (lit "v39"))))
          [(Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "from_lit_1"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Short (implode (lit "Var")))) [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "cml_read_var"))),
                      Ident («namespace».Short (implode (lit "v2")))]]),
            (Pcon (some («namespace».Short (implode (lit "Exp_if"))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v8")))]],
                  Fun (implode (lit "v5"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                Ident («namespace».Short (implode (lit "v7")))]],
                        Fun (implode (lit "v4"))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                      Ident («namespace».Short (implode (lit "v6")))]],
                              Fun (implode (lit "v3"))
                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "If")))))
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v3")))]])])])]),
            (Pcon (some («namespace».Short (implode (lit "Unop"))))
                [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v10")))]],
                  Fun (implode (lit "v9"))
                    (Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "from_un_op"))),
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v9")))]])]),
            (Pcon (some («namespace».Short (implode (lit "Binop"))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v16")))]],
                  Fun (implode (lit "v14"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                Ident («namespace».Short (implode (lit "v15")))]],
                        Fun (implode (lit "v13"))
                          (Let (some (implode (lit "v12"))) (Lit (StrLit (implode (lit " l"))))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v14"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "from_bin_op"))),
                                                Ident («namespace».Short (implode (lit "v17")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Ident")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [Ident («namespace».Short (implode (lit "v12")))]]],
                                        Ident («namespace».Short (implode (lit "v13")))]]]))])]),
            (Pcon (some («namespace».Short (implode (lit "Arrlen")))) [Pvar (implode (lit "v19"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v19")))]],
                  Fun (implode (lit "v18"))
                    (Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "cml_get_arr_dim"))),
                            Ident («namespace».Short (implode (lit "v18")))]])]),
            (Pcon (some («namespace».Short (implode (lit "Arrsel"))))
                [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v24")))]],
                  Fun (implode (lit "v22"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                Ident («namespace».Short (implode (lit "v23")))]],
                        Fun (implode (lit "v21"))
                          (Let (some (implode (lit "v20"))) (Lit (StrLit (implode (lit " arr"))))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v20")))],
                                    Ident («namespace».Short (implode (lit "v22"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Asub")))))
                                          [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "cml_get_arr_data"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Ident")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Short")))))
                                                      [Ident («namespace».Short (implode (lit "v20")))]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v21"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]))])]),
            (Pcon (some («namespace».Short (implode (lit "Funcall"))))
                [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "map_from_exp"))),
                          Ident («namespace».Short (implode (lit "v26")))]],
                  Fun (implode (lit "v25"))
                    (Con (some («namespace».Short (implode (lit "Inr"))))
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "cml_fapp"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        Lit (StrLit (implode (lit "dfy_")))],
                                    Ident («namespace».Short (implode (lit "v27")))]],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                Ident («namespace».Short (implode (lit "v25")))]]])]),
            (Pcon (some («namespace».Short (implode (lit "Forall"))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Old")))) [Pvar (implode (lit "v30"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Oldheap")))) [Pvar (implode (lit "v31"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Let"))))
                [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Forallheap"))))
                [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Prev")))) [Pvar (implode (lit "v36"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Prevheap")))) [Pvar (implode (lit "v37"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))]),
            (Pcon (some («namespace».Short (implode (lit "Setprev")))) [Pvar (implode (lit "v38"))],
              Con (some («namespace».Short (implode (lit "Inl"))))
                [Lit (StrLit (implode (lit "from_exp: Unsupported expression")))])]),
      (implode (lit "map_from_exp"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "bind"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "from_exp_1"))),
                          Ident («namespace».Short (implode (lit "v4")))]],
                  Fun (implode (lit "v2"))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "map_from_exp"))),
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Fun (implode (lit "v1"))
                          (Con (some («namespace».Short (implode (lit "Inr"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])])])])]
    (implode (lit "map_from_exp"))

/- HOL4: dafny_to_cakemlProg_env_33 =
  write «from_exp_1» from_exp_1_v (write «map_from_exp» map_from_exp_v dafny_to_cakemlProg_env_32) -/
def dafny_to_cakemlProg_env_33 : sem_env v :=
  write (implode (lit "from_exp_1")) from_exp_1_v
    (write (implode (lit "map_from_exp")) map_from_exp_v dafny_to_cakemlProg_env_32)

/- HOL4: map_from_exp_tup_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_33 init_env)
    [(«map_from_exp_tup»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              App Opapp
                [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v4»)]];
                 Fun «v2»
                   (App Opapp
                      [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_from_exp_tup»); Var (Short «v5»)]];
                       Fun «v1»
                         (Con (SOME (Short «Inr»))
                            [Con (SOME (Short «::»)) [Tuple [Var (Short «v2»); Var (Short «v3»)]; Var (Short «v1»)]])])])])])]
    «map_from_exp_tup» -/
def map_from_exp_tup_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_33 init_env)
    [(implode (lit "map_from_exp_tup"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Inr"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "bind"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "from_exp_1"))),
                                Ident («namespace».Short (implode (lit "v4")))]],
                        Fun (implode (lit "v2"))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "bind"))),
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "map_from_exp_tup"))),
                                      Ident («namespace».Short (implode (lit "v5")))]],
                              Fun (implode (lit "v1"))
                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        Ident («namespace».Short (implode (lit "v1")))]])])])])])]
    (implode (lit "map_from_exp_tup"))

/- HOL4: dafny_to_cakemlProg_env_34 = write «map_from_exp_tup» map_from_exp_tup_v dafny_to_cakemlProg_env_33 -/
def dafny_to_cakemlProg_env_34 : sem_env v :=
  write (implode (lit "map_from_exp_tup")) map_from_exp_tup_v dafny_to_cakemlProg_env_33

/- HOL4: from_rhs_exp_v =
  Closure (merge_env dafny_to_cakemlProg_env_34 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Exprhs»)) [Pvar «v1»],App Opapp [Var (Short «from_exp_1»); Var (Short «v1»)]);
        (Pcon (SOME (Short «Arralloc»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
         App Opapp
           [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v6»)]];
            Fun «v3»
              (App Opapp
                 [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v5»)]];
                  Fun «v2»
                    (Con (SOME (Short «Inr»))
                       [App Opapp [App Opapp [Var (Short «cml_alloc_arr»); Var (Short «v3»)]; Var (Short «v2»)]])])])]) -/
def from_rhs_exp_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_34 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Exprhs")))) [Pvar (implode (lit "v1"))],
          App Opapp
            [Ident («namespace».Short (implode (lit "from_exp_1"))), Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Arralloc"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bind"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "from_exp_1"))),
                      Ident («namespace».Short (implode (lit "v6")))]],
              Fun (implode (lit "v3"))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "from_exp_1"))),
                            Ident («namespace».Short (implode (lit "v5")))]],
                    Fun (implode (lit "v2"))
                      (Con (some («namespace».Short (implode (lit "Inr"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "cml_alloc_arr"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v2")))]])])])])

/- HOL4: dafny_to_cakemlProg_env_35 = write «from_rhs_exp» from_rhs_exp_v dafny_to_cakemlProg_env_34 -/
def dafny_to_cakemlProg_env_35 : sem_env v :=
  write (implode (lit "from_rhs_exp")) from_rhs_exp_v dafny_to_cakemlProg_env_34

/- HOL4: cml_tmp_vname_v =
  Closure (merge_env dafny_to_cakemlProg_env_35 init_env) «v1»
    (App Opapp
       [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «_tmp»)];
        App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]) -/
def cml_tmp_vname_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_35 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
            Lit (StrLit (implode (lit "_tmp")))],
        App Opapp
          [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: dafny_to_cakemlProg_env_36 = write «cml_tmp_vname» cml_tmp_vname_v dafny_to_cakemlProg_env_35 -/
def dafny_to_cakemlProg_env_36 : sem_env v :=
  write (implode (lit "cml_tmp_vname")) cml_tmp_vname_v dafny_to_cakemlProg_env_35

/- HOL4: assign_single_v =
  Closure (merge_env dafny_to_cakemlProg_env_36 init_env) «v8»
    (Fun «v7»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «Varlhs»)) [Pvar «v1»],
            Con (SOME (Short «Inr»))
              [Con (SOME (Long «Ast» (Short «App»)))
                 [Con (SOME (Long «Ast» (Short «Opassign»))) [];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Ident»)))
                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]];
                     Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]]]);
           (Pcon (SOME (Short «Arrsellhs»)) [Pvar «v6»; Pvar «v5»],
            App Opapp
              [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v6»)]];
               Fun «v4»
                 (App Opapp
                    [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v5»)]];
                     Fun «v3»
                       (Let (SOME «v2») (Lit (StrLit « arr»))
                          (Con (SOME (Short «Inr»))
                             [Con (SOME (Long «Ast» (Short «Let»)))
                                [Con (SOME (Short «Some»)) [Var (Short «v2»)]; Var (Short «v4»);
                                 Con (SOME (Long «Ast» (Short «App»)))
                                   [Con (SOME (Long «Ast» (Short «Aupdate»))) [];
                                    Con (SOME (Short «::»))
                                      [App Opapp
                                         [Var (Short «cml_get_arr_data»);
                                          Con (SOME (Long «Ast» (Short «Ident»)))
                                            [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]];
                                       Con (SOME (Short «::»))
                                         [Var (Short «v3»);
                                          Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]]]]]))])])])) -/
def assign_single_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_36 init_env) (implode (lit "v8"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "Varlhs")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Inr"))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign")))))
                      [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                              [Ident («namespace».Short (implode (lit "v1")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
          (Pcon (some («namespace».Short (implode (lit "Arrsellhs"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bind"))),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "from_exp_1"))),
                        Ident («namespace».Short (implode (lit "v6")))]],
                Fun (implode (lit "v4"))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bind"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "from_exp_1"))),
                              Ident («namespace».Short (implode (lit "v5")))]],
                      Fun (implode (lit "v3"))
                        (Let (some (implode (lit "v2"))) (Lit (StrLit (implode (lit " arr"))))
                          (Con (some («namespace».Short (implode (lit "Inr"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                [Con (some («namespace».Short (implode (lit "Some"))))
                                    [Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v4"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Aupdate")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "cml_get_arr_data"))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Ident")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Short")))))
                                                    [Ident («namespace».Short (implode (lit "v2")))]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v7"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]))])])]))

/- HOL4: dafny_to_cakemlProg_env_37 = write «assign_single» assign_single_v dafny_to_cakemlProg_env_36 -/
def dafny_to_cakemlProg_env_37 : sem_env v :=
  write (implode (lit "assign_single")) assign_single_v dafny_to_cakemlProg_env_36

/- HOL4: seqs_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_37 init_env)
    [(«seqs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],
          Con (SOME (Long «Ast» (Short «Con»))) [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Let»)))
            [Con (SOME (Short «None»)) []; Var (Short «v2»); App Opapp [Var (Short «seqs»); Var (Short «v1»)]])])]
    «seqs» -/
def seqs_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_37 init_env)
    [(implode (lit "seqs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                [Con (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                [Con (some («namespace».Short (implode (lit "None")))) [],
                  Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "seqs"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "seqs"))

/- HOL4: dafny_to_cakemlProg_env_38 = write «seqs» seqs_v dafny_to_cakemlProg_env_37 -/
def dafny_to_cakemlProg_env_38 : sem_env v := write (implode (lit "seqs")) seqs_v dafny_to_cakemlProg_env_37

/- HOL4: par_assign_v =
  Closure (merge_env dafny_to_cakemlProg_env_38 init_env) «v7»
    (Fun «v8»
       (Let (SOME «v5»)
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «genlist»));
                 Fun «v6» (App Opapp [Var (Short «cml_tup_vname»); Var (Short «v6»)])];
              App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]])
          (App Opapp
             [App Opapp
                [Var (Short «bind»);
                 If
                   (App (Test Equal IntT)
                      [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v7»)];
                       App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]])
                   (App Opapp
                      [App Opapp [App Opapp [Var (Short «result_mmap2»); Var (Short «assign_single»)]; Var (Short «v7»)];
                       App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             App Opapp
                               [App Opapp
                                  [Var (Short «o»);
                                   Fun «v1» (Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v1»)])];
                                Fun «v2» (Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)])]];
                          Var (Short «v5»)]]) (Con (SOME (Short «Inr»)) [Con (SOME (Short «[]»)) []])];
              Fun «v4»
                (Con (SOME (Short «Inr»))
                   [Con (SOME (Long «Ast» (Short «Mat»)))
                      [App Opapp [Var (Short «stuple»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v8»)]];
                       Con (SOME (Short «::»))
                         [Tuple
                            [App Opapp
                               [Var (Short «pstuple»);
                                App Opapp
                                  [App Opapp
                                     [Var (Long «List» (Short «map»));
                                      Fun «v3» (Con (SOME (Long «Ast» (Short «Pvar»))) [Var (Short «v3»)])];
                                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v5»)]]];
                             App Opapp [Var (Short «seqs»); Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]]])]))) -/
def par_assign_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_38 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Let (some (implode (lit "v5")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                Fun (implode (lit "v6"))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "cml_tup_vname"))),
                      Ident («namespace».Short (implode (lit "v6")))])],
            App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                Ident («namespace».Short (implode (lit "v8")))]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "bind"))),
                If
                  (App (Test ast.Equal IntT)
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v7")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v8")))]])
                  (App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "result_mmap2"))),
                              Ident («namespace».Short (implode (lit "assign_single")))],
                          Ident («namespace».Short (implode (lit "v7")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "o"))),
                                      Fun (implode (lit "v1"))
                                        (Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Ident («namespace».Short (implode (lit "v1")))])],
                                  Fun (implode (lit "v2"))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Ident («namespace».Short (implode (lit "v2")))])]],
                          Ident («namespace».Short (implode (lit "v5")))]])
                  (Con (some («namespace».Short (implode (lit "Inr"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) []])],
            Fun (implode (lit "v4"))
              (Con (some («namespace».Short (implode (lit "Inr"))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "stuple"))),
                          App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                              Ident («namespace».Short (implode (lit "v8")))]],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con none
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "pstuple"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v3"))
                                            (Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Pvar")))))
                                              [Ident («namespace».Short (implode (lit "v3")))])],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "rev")))),
                                          Ident («namespace».Short (implode (lit "v5")))]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "seqs"))),
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])])))

/- HOL4: dafny_to_cakemlProg_env_39 = write «par_assign» par_assign_v dafny_to_cakemlProg_env_38 -/
def dafny_to_cakemlProg_env_39 : sem_env v :=
  write (implode (lit "par_assign")) par_assign_v dafny_to_cakemlProg_env_38

/- HOL4: to_string_v =
  Closure (merge_env dafny_to_cakemlProg_env_39 init_env) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «Boolt»)) [],
            Con (SOME (Short «Inr»))
              [Con (SOME (Long «Ast» (Short «If»)))
                 [Var (Short «v2»);
                  Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «true»)]];
                  Con (SOME (Long «Ast» (Short «Lit»)))
                    [Con (SOME (Long «Ast» (Short «Strlit»))) [Lit (StrLit «false»)]]]]);
           (Pcon (SOME (Short «Intt»)) [],
            Con (SOME (Short «Inr»))
              [App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «cml_fapp»); Con (SOME (Short «[]»)) []];
                     Var (Short «cml_int_to_string_name»)];
                  Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]);
           (Pcon (SOME (Short «Strt»)) [],Con (SOME (Short «Inr»)) [Var (Short «v2»)]);
           (Pcon (SOME (Short «Arrt»)) [Pvar «v1»],Con (SOME (Short «Inl»)) [Lit (StrLit «to_string: Unsupported»)])])) -/
def to_string_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_39 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "Boolt")))) [],
            Con (some («namespace».Short (implode (lit "Inr"))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                          [Lit (StrLit (implode (lit "true")))]],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                          [Lit (StrLit (implode (lit "false")))]]]]),
          (Pcon (some («namespace».Short (implode (lit "Intt")))) [],
            Con (some («namespace».Short (implode (lit "Inr"))))
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "cml_fapp"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Ident («namespace».Short (implode (lit "cml_int_to_string_name")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]),
          (Pcon (some («namespace».Short (implode (lit "Strt")))) [],
            Con (some («namespace».Short (implode (lit "Inr")))) [Ident («namespace».Short (implode (lit "v2")))]),
          (Pcon (some («namespace».Short (implode (lit "Arrt")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Inl"))))
              [Lit (StrLit (implode (lit "to_string: Unsupported")))])]))

/- HOL4: dafny_to_cakemlProg_env_40 = write «to_string» to_string_v dafny_to_cakemlProg_env_39 -/
def dafny_to_cakemlProg_env_40 : sem_env v :=
  write (implode (lit "to_string")) to_string_v dafny_to_cakemlProg_env_39

/- HOL4: loop_name_v =
  Closure (merge_env dafny_to_cakemlProg_env_40 init_env) «v1»
    (App Opapp
       [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit « w»)];
        App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]) -/
def loop_name_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_40 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
            Lit (StrLit (implode (lit " w")))],
        App Opapp
          [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: dafny_to_cakemlProg_env_41 = write «loop_name» loop_name_v dafny_to_cakemlProg_env_40 -/
def dafny_to_cakemlProg_env_41 : sem_env v :=
  write (implode (lit "loop_name")) loop_name_v dafny_to_cakemlProg_env_40

/- HOL4: from_stmt_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_41 init_env)
    [(«from_stmt»,«v42»,
      Fun «v43»
        (Mat (Var (Short «v42»))
           [(Pcon (SOME (Short «Skip»)) [],
             Con (SOME (Short «Inr»))
               [Con (SOME (Long «Ast» (Short «Con»))) [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Assert»)) [Pvar «v1»],
             Con (SOME (Short «Inr»))
               [Con (SOME (Long «Ast» (Short «Con»))) [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «Then»)) [Pvar «v5»; Pvar «v4»],
             App Opapp
               [App Opapp
                  [Var (Short «bind»);
                   App Opapp [App Opapp [Var (Short «from_stmt»); Var (Short «v5»)]; Var (Short «v43»)]];
                Fun «v3»
                  (App Opapp
                     [App Opapp
                        [Var (Short «bind»);
                         App Opapp [App Opapp [Var (Short «from_stmt»); Var (Short «v4»)]; Var (Short «v43»)]];
                      Fun «v2»
                        (Con (SOME (Short «Inr»))
                           [Con (SOME (Long «Ast» (Short «Let»)))
                              [Con (SOME (Short «None»)) []; Var (Short «v3»); Var (Short «v2»)]])])]);
            (Pcon (SOME (Short «If»)) [Pvar «v11»; Pvar «v10»; Pvar «v9»],
             App Opapp
               [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v11»)]];
                Fun «v8»
                  (App Opapp
                     [App Opapp
                        [Var (Short «bind»);
                         App Opapp [App Opapp [Var (Short «from_stmt»); Var (Short «v10»)]; Var (Short «v43»)]];
                      Fun «v7»
                        (App Opapp
                           [App Opapp
                              [Var (Short «bind»);
                               App Opapp [App Opapp [Var (Short «from_stmt»); Var (Short «v9»)]; Var (Short «v43»)]];
                            Fun «v6»
                              (Con (SOME (Short «Inr»))
                                 [Con (SOME (Long «Ast» (Short «If»)))
                                    [Var (Short «v8»); Var (Short «v7»); Var (Short «v6»)]])])])]);
            (Pcon (SOME (Short «Dec»)) [Pvar «v16»; Pvar «v15»],
             Mat (Var (Short «v16»))
               [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                 App Opapp
                   [App Opapp
                      [Var (Short «bind»);
                       App Opapp [App Opapp [Var (Short «from_stmt»); Var (Short «v15»)]; Var (Short «v43»)]];
                    Fun «v12»
                      (Con (SOME (Short «Inr»))
                         [App Opapp
                            [App Opapp
                               [Var (Short «cml_new_refs»);
                                Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]];
                             Var (Short «v12»)]])])]);
            (Pcon (SOME (Short «Assign»)) [Pvar «v18»],
             App Opapp
               [App Opapp
                  [Var (Short «bind»);
                   App Opapp
                     [App Opapp [Var (Short «result_mmap»); Var (Short «from_rhs_exp»)];
                      App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v18»)]]];
                Fun «v17»
                  (App Opapp
                     [App Opapp
                        [Var (Short «par_assign»);
                         App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v18»)]];
                      Var (Short «v17»)])]);
            (Pcon (SOME (Short «While»)) [Pvar «v26»; Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
             App Opapp
               [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v26»)]];
                Fun «v21»
                  (App Opapp
                     [App Opapp
                        [Var (Short «bind»);
                         App Opapp
                           [App Opapp [Var (Short «from_stmt»); Var (Short «v22»)];
                            App (Arith Add IntT) [Var (Short «v43»); Lit (IntLit 1)]]];
                      Fun «v20»
                        (Let (SOME «v19»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «cml_fapp»); Con (SOME (Short «[]»)) []];
                                  App Opapp [Var (Short «loop_name»); Var (Short «v43»)]];
                               Con (SOME (Short «::»))
                                 [Con (SOME (Long «Ast» (Short «Con»)))
                                    [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []];
                                  Con (SOME (Short «[]»)) []]])
                           (Con (SOME (Short «Inr»))
                              [Con (SOME (Long «Ast» (Short «Letrec»)))
                                 [Con (SOME (Short «::»))
                                    [Tuple
                                       [App Opapp [Var (Short «loop_name»); Var (Short «v43»)];
                                        Tuple
                                          [Lit (StrLit «»);
                                           Con (SOME (Long «Ast» (Short «If»)))
                                             [Var (Short «v21»);
                                              Con (SOME (Long «Ast» (Short «Let»)))
                                                [Con (SOME (Short «None»)) []; Var (Short «v20»); Var (Short «v19»)];
                                              Con (SOME (Long «Ast» (Short «Con»)))
                                                [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]]]];
                                     Con (SOME (Short «[]»)) []]; Var (Short «v19»)]]))])]);
            (Pcon (SOME (Short «Print»)) [Pvar «v32»; Pvar «v31»],
             App Opapp
               [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v32»)]];
                Fun «v30»
                  (App Opapp
                     [App Opapp
                        [Var (Short «bind»);
                         App Opapp [App Opapp [Var (Short «to_string»); Var (Short «v30»)]; Var (Short «v31»)]];
                      Fun «v29»
                        (Let (SOME «v28») (Lit (StrLit « l»))
                           (Let (SOME «v27»)
                              (Con (SOME (Long «Ast» (Short «App»)))
                                 [Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «»)];
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v28»)]];
                                     Con (SOME (Short «::»))
                                       [Con (SOME (Long «Ast» (Short «App»)))
                                          [Con (SOME (Long «Ast» (Short «Aw8alloc»))) [];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Lit»)))
                                                [Con (SOME (Long «Ast» (Short «Intlit»))) [Lit (IntLit 0)]];
                                              Con (SOME (Short «::»))
                                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                                   [Con (SOME (Long «Ast» (Short «Word8»))) [Lit (Word8 0w)]];
                                                 Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]])
                              (Con (SOME (Short «Inr»))
                                 [Con (SOME (Long «Ast» (Short «Let»)))
                                    [Con (SOME (Short «Some»)) [Var (Short «v28»)]; Var (Short «v29»);
                                     Var (Short «v27»)]])))])]);
            (Pcon (SOME (Short «Metcall»)) [Pvar «v41»; Pvar «v40»; Pvar «v39»],
             App Opapp
               [App Opapp [Var (Short «bind»); App Opapp [Var (Short «map_from_exp»); Var (Short «v39»)]];
                Fun «v38»
                  (Let (SOME «v37»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «cml_fapp»); Con (SOME (Short «[]»)) []];
                            App Opapp
                              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «dfy_»)]; Var (Short «v40»)]];
                         App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v38»)]])
                     (Let (SOME «v36») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v41»)])
                        (Let (SOME «v34»)
                           (App Opapp
                              [App Opapp
                                 [Var (Long «List» (Short «genlist»));
                                  Fun «v35»
                                    (Con (SOME (Long «Ast» (Short «Ident»)))
                                       [Con (SOME (Long «Ast» (Short «Short»)))
                                          [App Opapp [Var (Short «cml_tup_vname»); Var (Short «v35»)]]])];
                               Var (Short «v36»)])
                           (App Opapp
                              [App Opapp
                                 [Var (Short «bind»);
                                  App Opapp [App Opapp [Var (Short «par_assign»); Var (Short «v41»)]; Var (Short «v34»)]];
                               Fun «v33»
                                 (Con (SOME (Short «Inr»))
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «cml_tup_case»); Var (Short «v36»)]; Var (Short «v37»)];
                                        Var (Short «v33»)]])]))))]);
            (Pcon (SOME (Short «Return»)) [],
             Con (SOME (Short «Inr»))
               [Con (SOME (Long «Ast» (Short «Raise»)))
                  [Con (SOME (Long «Ast» (Short «Con»)))
                     [Con (SOME (Short «Some»))
                        [App Opapp [App Opapp [Var (Short «mk_id»); Con (SOME (Short «[]»)) []]; Lit (StrLit «Return»)]];
                      Con (SOME (Short «[]»)) []]]])]))] «from_stmt» -/
def from_stmt_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_41 init_env)
    [(implode (lit "from_stmt"), implode (lit "v42"),
        Fun (implode (lit "v43"))
          (Mat (Ident («namespace».Short (implode (lit "v42"))))
            [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "Assert")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                      [Con (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "Then"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "from_stmt"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v43")))]],
                    Fun (implode (lit "v3"))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "from_stmt"))),
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v43")))]],
                          Fun (implode (lit "v2"))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                    Ident («namespace».Short (implode (lit "v3"))),
                                    Ident («namespace».Short (implode (lit "v2")))]])])]),
              (Pcon (some («namespace».Short (implode (lit "If"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "from_exp_1"))),
                            Ident («namespace».Short (implode (lit "v11")))]],
                    Fun (implode (lit "v8"))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "from_stmt"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v43")))]],
                          Fun (implode (lit "v7"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "from_stmt"))),
                                            Ident («namespace».Short (implode (lit "v9")))],
                                        Ident («namespace».Short (implode (lit "v43")))]],
                                Fun (implode (lit "v6"))
                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "If")))))
                                        [Ident («namespace».Short (implode (lit "v8"))),
                                          Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v6")))]])])])]),
              (Pcon (some («namespace».Short (implode (lit "Dec"))))
                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Mat (Ident («namespace».Short (implode (lit "v16"))))
                  [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "from_stmt"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v43")))]],
                          Fun (implode (lit "v12"))
                            (Con (some («namespace».Short (implode (lit "Inr"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "cml_new_refs"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v14"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Ident («namespace».Short (implode (lit "v12")))]])])]),
              (Pcon (some («namespace».Short (implode (lit "Assign")))) [Pvar (implode (lit "v18"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "result_mmap"))),
                                Ident («namespace».Short (implode (lit "from_rhs_exp")))],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident («namespace».Short (implode (lit "snd")))],
                                Ident («namespace».Short (implode (lit "v18")))]]],
                    Fun (implode (lit "v17"))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "par_assign"))),
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Ident («namespace».Short (implode (lit "fst")))],
                                  Ident («namespace».Short (implode (lit "v18")))]],
                          Ident («namespace».Short (implode (lit "v17")))])]),
              (Pcon (some («namespace».Short (implode (lit "While"))))
                  [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24")),
                    Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "from_exp_1"))),
                            Ident («namespace».Short (implode (lit "v26")))]],
                    Fun (implode (lit "v21"))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "from_stmt"))),
                                      Ident («namespace».Short (implode (lit "v22")))],
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v43"))), Lit (IntLit (int_of_num 1))]]],
                          Fun (implode (lit "v20"))
                            (Let (some (implode (lit "v19")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "cml_fapp"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "loop_name"))),
                                          Ident («namespace».Short (implode (lit "v43")))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (Con (some («namespace».Short (implode (lit "Inr"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Letrec")))))
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con none
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "loop_name"))),
                                                  Ident («namespace».Short (implode (lit "v43")))],
                                              Con none
                                                [Lit (StrLit (implode [])),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "If")))))
                                                    [Ident («namespace».Short (implode (lit "v21"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Let")))))
                                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Ident («namespace».Short (implode (lit "v20"))),
                                                          Ident («namespace».Short (implode (lit "v19")))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Con")))))
                                                        [Con (some («namespace».Short (implode (lit "None")))) [],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v19")))]]))])]),
              (Pcon (some («namespace».Short (implode (lit "Print"))))
                  [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "from_exp_1"))),
                            Ident («namespace».Short (implode (lit "v32")))]],
                    Fun (implode (lit "v30"))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "bind"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "to_string"))),
                                      Ident («namespace».Short (implode (lit "v30")))],
                                  Ident («namespace».Short (implode (lit "v31")))]],
                          Fun (implode (lit "v29"))
                            (Let (some (implode (lit "v28"))) (Lit (StrLit (implode (lit " l"))))
                              (Let (some (implode (lit "v27")))
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ffi")))))
                                      [Lit (StrLit (implode []))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [Ident («namespace».Short (implode (lit "v28")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Aw8alloc")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lit")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Intlit")))))
                                                          [Lit (IntLit (int_of_num 0))]],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Lit")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "Ast"))
                                                                  («namespace».Short (implode (lit "Word8")))))
                                                              [Lit (Word8 (n2w 0))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                (Con (some («namespace».Short (implode (lit "Inr"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Let")))))
                                      [Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v28")))],
                                        Ident («namespace».Short (implode (lit "v29"))),
                                        Ident («namespace».Short (implode (lit "v27")))]])))])]),
              (Pcon (some («namespace».Short (implode (lit "Metcall"))))
                  [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "bind"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "map_from_exp"))),
                            Ident («namespace».Short (implode (lit "v39")))]],
                    Fun (implode (lit "v38"))
                      (Let (some (implode (lit "v37")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "cml_fapp"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "String"))
                                            («namespace».Short (implode (lit "strcat")))),
                                        Lit (StrLit (implode (lit "dfy_")))],
                                    Ident («namespace».Short (implode (lit "v40")))]],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                Ident («namespace».Short (implode (lit "v38")))]])
                        (Let (some (implode (lit "v36")))
                          (App Opapp
                            [Ident
                                («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                              Ident («namespace».Short (implode (lit "v41")))])
                          (Let (some (implode (lit "v34")))
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "genlist")))),
                                    Fun (implode (lit "v35"))
                                      (Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Ident")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "cml_tup_vname"))),
                                                  Ident («namespace».Short (implode (lit "v35")))]]])],
                                Ident («namespace».Short (implode (lit "v36")))])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "bind"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "par_assign"))),
                                            Ident («namespace».Short (implode (lit "v41")))],
                                        Ident («namespace».Short (implode (lit "v34")))]],
                                Fun (implode (lit "v33"))
                                  (Con (some («namespace».Short (implode (lit "Inr"))))
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "cml_tup_case"))),
                                                  Ident («namespace».Short (implode (lit "v36")))],
                                              Ident («namespace».Short (implode (lit "v37")))],
                                          Ident («namespace».Short (implode (lit "v33")))]])]))))]),
              (Pcon (some («namespace».Short (implode (lit "Return")))) [],
                Con (some («namespace».Short (implode (lit "Inr"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                          [Con (some («namespace».Short (implode (lit "Some"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "mk_id"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Lit (StrLit (implode (lit "Return")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]])]))]
    (implode (lit "from_stmt"))

/- HOL4: dafny_to_cakemlProg_env_42 = write «from_stmt» from_stmt_v dafny_to_cakemlProg_env_41 -/
def dafny_to_cakemlProg_env_42 : sem_env v :=
  write (implode (lit "from_stmt")) from_stmt_v dafny_to_cakemlProg_env_41

/- HOL4: set_up_in_refs_v =
  Recclosure (merge_env dafny_to_cakemlProg_env_42 init_env)
    [(«set_up_in_refs»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Let»)))
               [Con (SOME (Short «Some»)) [Var (Short «v2»)];
                Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opref»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]]; Con (SOME (Short «[]»)) []]];
                App Opapp [App Opapp [Var (Short «set_up_in_refs»); Var (Short «v1»)]; Var (Short «v3»)]])]))]
    «set_up_in_refs» -/
def set_up_in_refs_v : v :=
  Recclosure (merge_env dafny_to_cakemlProg_env_42 init_env)
    [(implode (lit "set_up_in_refs"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v2")))],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Short")))))
                                  [Ident («namespace».Short (implode (lit "v2")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "set_up_in_refs"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v3")))]])]))]
    (implode (lit "set_up_in_refs"))

/- HOL4: dafny_to_cakemlProg_env_43 = write «set_up_in_refs» set_up_in_refs_v dafny_to_cakemlProg_env_42 -/
def dafny_to_cakemlProg_env_43 : sem_env v :=
  write (implode (lit "set_up_in_refs")) set_up_in_refs_v dafny_to_cakemlProg_env_42

/- HOL4: set_up_cml_fun_v =
  Closure (merge_env dafny_to_cakemlProg_env_43 init_env) «v8»
    (Fun «v7»
       (Fun «v6»
          (Let (SOME «v5»)
             (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v7»)])
             (Let (SOME «v4») (App Opapp [App Opapp [Var (Short «set_up_in_refs»); Var (Short «v5»)]; Var (Short «v6»)])
                (Let (SOME «v3»)
                   (App Opapp
                      [App Opapp [Var (Short «cml_fun»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v5»)]];
                       Var (Short «v4»)])
                   (Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Tuple
                          [App Opapp
                             [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «dfy_»)]; Var (Short «v8»)];
                           Tuple [Var (Short «v2»); Var (Short «v1»)]])])))))) -/
def set_up_cml_fun_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_43 init_env) (implode (lit "v8"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v6"))
        (Let (some (implode (lit "v5")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Ident («namespace».Short (implode (lit "fst")))],
              Ident («namespace».Short (implode (lit "v7")))])
          (Let (some (implode (lit "v4")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "set_up_in_refs"))),
                    Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v3")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "cml_fun"))),
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v5")))]],
                  Ident («namespace».Short (implode (lit "v4")))])
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con none
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "String"))
                                    («namespace».Short (implode (lit "strcat")))),
                                Lit (StrLit (implode (lit "dfy_")))],
                            Ident («namespace».Short (implode (lit "v8")))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]])]))))))

/- HOL4: dafny_to_cakemlProg_env_44 = write «set_up_cml_fun» set_up_cml_fun_v dafny_to_cakemlProg_env_43 -/
def dafny_to_cakemlProg_env_44 : sem_env v :=
  write (implode (lit "set_up_cml_fun")) set_up_cml_fun_v dafny_to_cakemlProg_env_43

/- HOL4: from_member_decl_v =
  Closure (merge_env dafny_to_cakemlProg_env_44 init_env) «v23»
    (Mat (Var (Short «v23»))
       [(Pcon (SOME (Short «Method»))
           [Pvar «v14»; Pvar «v13»; Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
         App Opapp
           [App Opapp
              [Var (Short «bind»); App Opapp [App Opapp [Var (Short «from_stmt»); Var (Short «v6»)]; Lit (IntLit 0)]];
            Fun «v5»
              (Let (SOME «v4»)
                 (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v8»)])
                 (Let (SOME «v3»)
                    (App Opapp
                       [Var (Short «stuple»);
                        App Opapp
                          [App Opapp [Var (Long «List» (Short «map»)); Var (Short «cml_read_var»)]; Var (Short «v4»)]])
                    (Let (SOME «v2»)
                       (Con (SOME (Long «Ast» (Short «Handle»)))
                          [Var (Short «v5»);
                           Con (SOME (Short «::»))
                             [Tuple
                                [Con (SOME (Long «Ast» (Short «Pcon»)))
                                   [Con (SOME (Short «Some»))
                                      [App Opapp
                                         [App Opapp [Var (Short «mk_id»); Con (SOME (Short «[]»)) []];
                                          Lit (StrLit «Return»)]]; Con (SOME (Short «[]»)) []]; Var (Short «v3»)];
                              Con (SOME (Short «[]»)) []]])
                       (Let (SOME «v1»)
                          (App Opapp [App Opapp [Var (Short «cml_new_refs»); Var (Short «v4»)]; Var (Short «v2»)])
                          (Con (SOME (Short «Inr»))
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «set_up_cml_fun»); Var (Short «v14»)]; Var (Short «v13»)];
                                 Var (Short «v1»)]])))))]);
        (Pcon (SOME (Short «Function»))
           [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»; Pvar «v16»],
         App Opapp
           [App Opapp [Var (Short «bind»); App Opapp [Var (Short «from_exp_1»); Var (Short «v16»)]];
            Fun «v15»
              (Con (SOME (Short «Inr»))
                 [App Opapp
                    [App Opapp [App Opapp [Var (Short «set_up_cml_fun»); Var (Short «v22»)]; Var (Short «v21»)];
                     Var (Short «v15»)]])])]) -/
def from_member_decl_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_44 init_env) (implode (lit "v23"))
    (Mat (Ident («namespace».Short (implode (lit "v23"))))
      [(Pcon (some («namespace».Short (implode (lit "Method"))))
            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12")),
              Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
              Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bind"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "from_stmt"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Lit (IntLit (int_of_num 0))]],
              Fun (implode (lit "v5"))
                (Let (some (implode (lit "v4")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Ident («namespace».Short (implode (lit "fst")))],
                      Ident («namespace».Short (implode (lit "v8")))])
                  (Let (some (implode (lit "v3")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "stuple"))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "cml_read_var")))],
                            Ident («namespace».Short (implode (lit "v4")))]])
                    (Let (some (implode (lit "v2")))
                      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Pcon")))))
                                    [Con (some («namespace».Short (implode (lit "Some"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "mk_id"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Lit (StrLit (implode (lit "Return")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "cml_new_refs"))),
                                Ident («namespace».Short (implode (lit "v4")))],
                            Ident («namespace».Short (implode (lit "v2")))])
                        (Con (some («namespace».Short (implode (lit "Inr"))))
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "set_up_cml_fun"))),
                                        Ident («namespace».Short (implode (lit "v14")))],
                                    Ident («namespace».Short (implode (lit "v13")))],
                                Ident («namespace».Short (implode (lit "v1")))]])))))]),
        (Pcon (some («namespace».Short (implode (lit "Function"))))
            [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
              Pvar (implode (lit "v19")), Pvar (implode (lit "v18")), Pvar (implode (lit "v17")),
              Pvar (implode (lit "v16"))],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "bind"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "from_exp_1"))),
                      Ident («namespace».Short (implode (lit "v16")))]],
              Fun (implode (lit "v15"))
                (Con (some («namespace».Short (implode (lit "Inr"))))
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "set_up_cml_fun"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            Ident («namespace».Short (implode (lit "v21")))],
                        Ident («namespace».Short (implode (lit "v15")))]])])])

/- HOL4: dafny_to_cakemlProg_env_45 = write «from_member_decl» from_member_decl_v dafny_to_cakemlProg_env_44 -/
def dafny_to_cakemlProg_env_45 : sem_env v :=
  write (implode (lit "from_member_decl")) from_member_decl_v dafny_to_cakemlProg_env_44

/- HOL4: from_program_v =
  Closure (merge_env dafny_to_cakemlProg_env_45 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Program»)) [Pvar «v6»],
         Let (SOME «v5»)
           (Con (SOME (Long «Ast» (Short «Dexn»)))
              [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Lit (StrLit «Return»); Con (SOME (Short «[]»)) []])
           (App Opapp
              [App Opapp
                 [Var (Short «bind»);
                  App Opapp [App Opapp [Var (Short «result_mmap»); Var (Short «from_member_decl»)]; Var (Short «v6»)]];
               Fun «v4»
                 (Let (SOME «v3»)
                    (Con (SOME (Long «Ast» (Short «Dletrec»)))
                       [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Var (Short «v4»)])
                    (Let (SOME «v2»)
                       (Con (SOME (Long «Ast» (Short «Handle»)))
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «cml_fapp»); Con (SOME (Short «[]»)) []];
                                 Lit (StrLit «dfy_Main»)];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Con»)))
                                   [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []];
                                 Con (SOME (Short «[]»)) []]];
                           Con (SOME (Short «::»))
                             [Tuple
                                [Con (SOME (Long «Ast» (Short «Pcon»)))
                                   [Con (SOME (Short «Some»))
                                      [App Opapp
                                         [App Opapp [Var (Short «mk_id»); Con (SOME (Short «[]»)) []];
                                          Lit (StrLit «Return»)]]; Con (SOME (Short «[]»)) []];
                                 Con (SOME (Long «Ast» (Short «Con»)))
                                   [Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]];
                              Con (SOME (Short «[]»)) []]])
                       (Let (SOME «v1»)
                          (Con (SOME (Long «Ast» (Short «Dlet»)))
                             [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Con (SOME (Long «Ast» (Short «Pany»))) [];
                              Var (Short «v2»)])
                          (Con (SOME (Short «Inr»))
                             [Con (SOME (Short «::»))
                                [Var (Short «v5»);
                                 Con (SOME (Short «::»))
                                   [Var (Short «cml_dec_to_string_dlet»);
                                    Con (SOME (Short «::»))
                                      [Var (Short «cml_nat_to_string_dletrec»);
                                       Con (SOME (Short «::»))
                                         [Var (Short «cml_int_to_string_dlet»);
                                          Con (SOME (Short «::»))
                                            [Var (Short «v3»);
                                             Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]]]]]))))]))]) -/
def from_program_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_45 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Program")))) [Pvar (implode (lit "v6"))],
          Let (some (implode (lit "v5")))
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                Lit (StrLit (implode (lit "Return"))), Con (some («namespace».Short (implode (lit "[]")))) []])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "bind"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "result_mmap"))),
                            Ident («namespace».Short (implode (lit "from_member_decl")))],
                        Ident («namespace».Short (implode (lit "v6")))]],
                Fun (implode (lit "v4"))
                  (Let (some (implode (lit "v3")))
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                          [],
                        Ident («namespace».Short (implode (lit "v4")))])
                    (Let (some (implode (lit "v2")))
                      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "cml_fapp"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Lit (StrLit (implode (lit "dfy_Main")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Con")))))
                                    [Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Pcon")))))
                                    [Con (some («namespace».Short (implode (lit "Some"))))
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "mk_id"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              Lit (StrLit (implode (lit "Return")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Con")))))
                                    [Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Let (some (implode (lit "v1")))
                        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                              [],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany")))))
                              [],
                            Ident («namespace».Short (implode (lit "v2")))])
                        (Con (some («namespace».Short (implode (lit "Inr"))))
                          [Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "cml_dec_to_string_dlet"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "cml_nat_to_string_dletrec"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "cml_int_to_string_dlet"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                      []]]]]]]]))))]))])

/- HOL4: dafny_to_cakemlProg_env_46 = write «from_program» from_program_v dafny_to_cakemlProg_env_45 -/
def dafny_to_cakemlProg_env_46 : sem_env v :=
  write (implode (lit "from_program")) from_program_v dafny_to_cakemlProg_env_45

end dafny_to_cakemlProg
