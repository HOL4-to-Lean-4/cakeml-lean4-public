import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosInterp
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.FromClosProg
import CakeML.Compiler.Bootstrap.Translation.FromFlatProg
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
import CakeML.Compiler.Bootstrap.Translation.Generated.FromClosProg3
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_flatProg
open HOL
open ast (Andalso App Arith CharT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar StrLit Strcat Strlen Test W64 W8 WordT arith lop op opb pat prim_type test word_size)
open backend_common (chr_tag div_tag subscript_tag)
open clos_interp (clos_interp_el clos_interp_rev clos_interpreter clos_interpreter_body)
open explorerProg (CLOSLANG_EXP_TYPE)
open from_closProg (from_closProg_env_147)
open ml_prog (empty_env eval_rel init_env merge_env write write_mod)
open ml_translator (NUM build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env state store_v v)

/- HOL4: flat_to_clos_dest_pat_v =
  Closure (merge_env empty_env (merge_env from_closProg_env_147 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «::»))
           [Pcon NONE [Pcon (SOME (Long «explorerProg» (Short «Pvar»))) [Pvar «v8»]; Pvar «v7»];
            Pcon (SOME (Short «[]»)) []],Con (SOME (Short «Some»)) [Con NONE [Var (Short «v8»); Var (Short «v7»)]]);
        (Pvar «v12»,Con (SOME (Short «None»)) [])]) -/
def flat_to_clos_dest_pat_v : v :=
  Closure (merge_env empty_env (merge_env from_closProg_env_147 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "::"))))
            [Pcon none
                [Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pvar")))))
                    [Pvar (implode (lit "v8"))],
                  Pvar (implode (lit "v7"))],
              Pcon (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))]]),
        (Pvar (implode (lit "v12")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_flatProg_env = write «flat_to_clos_dest_pat» flat_to_clos_dest_pat_v empty_env -/
def from_flatProg_env : sem_env v :=
  write (implode (lit "flat_to_clos_dest_pat")) flat_to_clos_dest_pat_v empty_env

/- HOL4: flat_to_clos_arg1_v =
  Closure (merge_env from_flatProg_env (merge_env from_closProg_env_147 init_env)) «v8»
    (Fun «v7»
       (Mat (Var (Short «v8»))
          [(Pcon (SOME (Short «::»)) [Pvar «v3»; Pcon (SOME (Short «[]»)) []],
            App Opapp [Var (Short «v7»); Var (Short «v3»)]);
           (Pvar «v6»,
            Con (SOME (Long «explorerProg» (Short «Let_3»)))
              [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v8»);
               Con (SOME (Long «explorerProg» (Short «Var_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]])])) -/
def flat_to_clos_arg1_v : v :=
  Closure (merge_env from_flatProg_env (merge_env from_closProg_env_147 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon (some («namespace».Short (implode (lit "::"))))
              [Pvar (implode (lit "v3")), Pcon (some («namespace».Short (implode (lit "[]")))) []],
            App Opapp [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v3")))]),
          (Pvar (implode (lit "v6")),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                Ident («namespace».Short (implode (lit "v8"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                      [],
                    Lit (IntLit (int_of_num 0))]])]))

/- HOL4: from_flatProg_env_0 = write «flat_to_clos_arg1» flat_to_clos_arg1_v from_flatProg_env -/
def from_flatProg_env_0 : sem_env v :=
  write (implode (lit "flat_to_clos_arg1")) flat_to_clos_arg1_v from_flatProg_env

/- HOL4: flat_to_clos_arg2_v =
  Closure (merge_env from_flatProg_env_0 (merge_env from_closProg_env_147 init_env)) «v14»
    (Fun «v13»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «::»)) [Pvar «v8»; Pcon (SOME (Short «::»)) [Pvar «v7»; Pcon (SOME (Short «[]»)) []]],
            App Opapp [App Opapp [Var (Short «v13»); Var (Short «v8»)]; Var (Short «v7»)]);
           (Pvar «v12»,
            Con (SOME (Long «explorerProg» (Short «Let_3»)))
              [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
               Con (SOME (Long «explorerProg» (Short «Var_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]])])) -/
def flat_to_clos_arg2_v : v :=
  Closure (merge_env from_flatProg_env_0 (merge_env from_closProg_env_147 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v13"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "::"))))
              [Pvar (implode (lit "v8")),
                Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v7")), Pcon (some («namespace».Short (implode (lit "[]")))) []]],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v7")))]),
          (Pvar (implode (lit "v12")),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                Ident («namespace».Short (implode (lit "v14"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                      [],
                    Lit (IntLit (int_of_num 0))]])]))

/- HOL4: from_flatProg_env_1 = write «flat_to_clos_arg2» flat_to_clos_arg2_v from_flatProg_env_0 -/
def from_flatProg_env_1 : sem_env v :=
  write (implode (lit "flat_to_clos_arg2")) flat_to_clos_arg2_v from_flatProg_env_0

/- HOL4: flat_to_clos_dest_nop_v =
  Closure (merge_env from_flatProg_env_1 (merge_env from_closProg_env_147 init_env)) «v86»
    (Fun «v85»
       (If
          (App Equality
             [Var (Short «v86»);
              Con (SOME (Long «explorerProg» (Short «Src»)))
                [Con (SOME (Long «Ast» (Short «Fromto»)))
                   [Con (SOME (Long «Ast» (Short «Intt»))) [];
                    Con (SOME (Long «Ast» (Short «Wordt»))) [Con (SOME (Long «Ast» (Short «W8»))) []]]]])
          (Mat (Var (Short «v85»))
             [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «::»)) [Pvar «v42»; Pvar «v41»],
               Mat (Var (Short «v42»))
                 [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v12»; Pvar «v11»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
                   Mat (Var (Short «v22»))
                     [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
                       Mat (Var (Short «v20»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Mat (Var (Short «v41»))
                             [(Pcon (SOME (Short «[]»)) [],
                               If
                                 (App Equality
                                    [Var (Short «v23»);
                                     Con (SOME (Long «explorerProg» (Short «Src»)))
                                       [Con (SOME (Long «Ast» (Short «Fromto»)))
                                          [Con (SOME (Long «Ast» (Short «Chart»))) [];
                                           Con (SOME (Long «Ast» (Short «Intt»))) []]]])
                                 (Con (SOME (Short «Some»)) [Var (Short «v21»)]) (Con (SOME (Short «None»)) []));
                              (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) [])]);
                          (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],Con (SOME (Short «None»)) [])])]);
                  (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v31»; Pvar «v30»; Pvar «v29»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
                   Con (SOME (Short «None»)) []);
                  (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v40»; Pvar «v39»],
                   Con (SOME (Short «None»)) [])])])
          (If
             (App Equality
                [Var (Short «v86»);
                 Con (SOME (Long «explorerProg» (Short «Src»)))
                   [Con (SOME (Long «Ast» (Short «Fromto»)))
                      [Con (SOME (Long «Ast» (Short «Intt»))) []; Con (SOME (Long «Ast» (Short «Chart»))) []]]])
             (Mat (Var (Short «v85»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «v84»; Pvar «v83»],
                  Mat (Var (Short «v84»))
                    [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v44»; Pvar «v43»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v47»; Pvar «v46»; Pvar «v45»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v49»; Pvar «v48»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v54»; Pvar «v53»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v57»; Pvar «v56»; Pvar «v55»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v66»; Pvar «v65»; Pvar «v64»],
                      Mat (Var (Short «v64»))
                        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                         (Pcon (SOME (Short «::»)) [Pvar «v63»; Pvar «v62»],
                          Mat (Var (Short «v62»))
                            [(Pcon (SOME (Short «[]»)) [],
                              Mat (Var (Short «v83»))
                                [(Pcon (SOME (Short «[]»)) [],
                                  If
                                    (App Equality
                                       [Var (Short «v65»);
                                        Con (SOME (Long «explorerProg» (Short «Src»)))
                                          [Con (SOME (Long «Ast» (Short «Fromto»)))
                                             [Con (SOME (Long «Ast» (Short «Wordt»)))
                                                [Con (SOME (Long «Ast» (Short «W8»))) []];
                                              Con (SOME (Long «Ast» (Short «Intt»))) []]]])
                                    (Con (SOME (Short «Some»)) [Var (Short «v63»)]) (Con (SOME (Short «None»)) []));
                                 (Pcon (SOME (Short «::»)) [Pvar «v59»; Pvar «v58»],Con (SOME (Short «None»)) [])]);
                             (Pcon (SOME (Short «::»)) [Pvar «v61»; Pvar «v60»],Con (SOME (Short «None»)) [])])]);
                     (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v70»; Pvar «v69»; Pvar «v68»; Pvar «v67»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v73»; Pvar «v72»; Pvar «v71»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v77»; Pvar «v76»; Pvar «v75»; Pvar «v74»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v80»; Pvar «v79»; Pvar «v78»],
                      Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v82»; Pvar «v81»],
                      Con (SOME (Short «None»)) [])])]) (Con (SOME (Short «None»)) [])))) -/
def flat_to_clos_dest_nop_v : v :=
  Closure (merge_env from_flatProg_env_1 (merge_env from_closProg_env_147 init_env)) (implode (lit "v86"))
    (Fun (implode (lit "v85"))
      (If
        (App Equality
          [Ident («namespace».Short (implode (lit "v86"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                          []]]]])
        (Mat (Ident («namespace».Short (implode (lit "v85"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
              Mat (Ident («namespace».Short (implode (lit "v42"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                      [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Var_local")))))
                      [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                      [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                      [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                    Mat (Ident («namespace».Short (implode (lit "v22"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                          Mat (Ident («namespace».Short (implode (lit "v20"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Mat (Ident («namespace».Short (implode (lit "v41"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      If
                                        (App Equality
                                          [Ident («namespace».Short (implode (lit "v23"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Src")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Fromto")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Chart")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Intt")))))
                                                      []]]])
                                        (Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v21")))])
                                        (Con (some («namespace».Short (implode (lit "None")))) [])),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                      Con (some («namespace».Short (implode (lit "None")))) [])]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                Con (some («namespace».Short (implode (lit "None")))) [])])]),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                      [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                        Pvar (implode (lit "v25"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                      [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                      [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                        Pvar (implode (lit "v32"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                      [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                      [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                    Con (some («namespace».Short (implode (lit "None")))) [])])])
        (If
          (App Equality
            [Ident («namespace».Short (implode (lit "v86"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart")))))
                        []]]])
          (Mat (Ident («namespace».Short (implode (lit "v85"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                Mat (Ident («namespace».Short (implode (lit "v84"))))
                  [(Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                        [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Handle")))))
                        [Pvar (implode (lit "v47")), Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                        [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                        [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_local")))))
                        [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                        [Pvar (implode (lit "v57")), Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                        [Pvar (implode (lit "v66")), Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                      Mat (Ident («namespace».Short (implode (lit "v64"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                            Mat (Ident («namespace».Short (implode (lit "v62"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat (Ident («namespace».Short (implode (lit "v83"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        If
                                          (App Equality
                                            [Ident («namespace».Short (implode (lit "v65"))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Src")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Fromto")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Wordt")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "W8")))))
                                                            []],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Intt")))))
                                                        []]]])
                                          (Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v63")))])
                                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                        Con (some («namespace».Short (implode (lit "None")))) [])]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                                  Con (some («namespace».Short (implode (lit "None")))) [])])]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                        [Pvar (implode (lit "v70")), Pvar (implode (lit "v69")), Pvar (implode (lit "v68")),
                          Pvar (implode (lit "v67"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                        [Pvar (implode (lit "v73")), Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                        [Pvar (implode (lit "v77")), Pvar (implode (lit "v76")), Pvar (implode (lit "v75")),
                          Pvar (implode (lit "v74"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec")))))
                        [Pvar (implode (lit "v80")), Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                        [Pvar (implode (lit "v82")), Pvar (implode (lit "v81"))],
                      Con (some («namespace».Short (implode (lit "None")))) [])])])
          (Con (some («namespace».Short (implode (lit "None")))) []))))

/- HOL4: from_flatProg_env_2 = write «flat_to_clos_dest_nop» flat_to_clos_dest_nop_v from_flatProg_env_1 -/
def from_flatProg_env_2 : sem_env v :=
  write (implode (lit "flat_to_clos_dest_nop")) flat_to_clos_dest_nop_v from_flatProg_env_1

/- HOL4: backend_common_runtime_exn_tag_v =
  Closure (merge_env from_flatProg_env_2 (merge_env from_closProg_env_147 init_env)) «v1»
    (App (Arith Add IntT) [App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v1»)]; Lit (IntLit 10)]) -/
def backend_common_runtime_exn_tag_v : v :=
  Closure (merge_env from_flatProg_env_2 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (App (Arith ast.Add IntT)
      [App (Arith ast.Mul IntT) [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v1")))],
        Lit (IntLit (int_of_num 10))])

/- HOL4: from_flatProg_env_3 =
  write «backend_common_runtime_exn_tag» backend_common_runtime_exn_tag_v from_flatProg_env_2 -/
def from_flatProg_env_3 : sem_env v :=
  write (implode (lit "backend_common_runtime_exn_tag")) backend_common_runtime_exn_tag_v from_flatProg_env_2

/- HOL4: NUM subscript_tag backend_common_subscript_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_flatProg_env_3 (merge_env from_closProg_env_147 init_env))
      (Lit (IntLit 3)) (build_state (refs ++ refs') po') backend_common_subscript_tag_v ∧
    (no_change_refs (Lit (IntLit 3)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_subscript_tag_v : v := (HOL.Aux.specPick fun x => NUM subscript_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_flatProg_env_3 (merge_env from_closProg_env_147 init_env))
          (Lit (IntLit (int_of_num 3))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 3))) → refs' = [])).val

/- HOL4: from_flatProg_env_4 = write «backend_common_subscript_tag» backend_common_subscript_tag_v from_flatProg_env_3 -/
def from_flatProg_env_4 : sem_env v :=
  write (implode (lit "backend_common_subscript_tag")) backend_common_subscript_tag_v from_flatProg_env_3

/- HOL4: flat_to_clos_copyword_checked_v =
  Closure (merge_env from_flatProg_env_4 (merge_env from_closProg_env_147 init_env)) «v7»
    (Fun «v6»
       (Fun «v5»
          (Let (SOME «v4»)
             (If (Var (Short «v6»))
                (Con (SOME (Long «explorerProg» (Short «Memop»))) [Con (SOME (Long «explorerProg» (Short «Length»))) []])
                (Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Lengthblock»))) []]))
             (Let (SOME «v3»)
                (Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                   [Var (Short «v7»);
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v7»);
                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                            [App Opapp
                               [Var (Short «backend_common_runtime_exn_tag»);
                                Var (Short «backend_common_subscript_tag»)]]]; Con (SOME (Short «[]»)) []]])
                (Let (SOME «v2»)
                   (If (Var (Short «v5»))
                      (Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v7»);
                          Con (SOME (Long «explorerProg» (Short «Memop»)))
                            [Con (SOME (Long «explorerProg» (Short «Copyword»)))
                               [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v7»); Lit (IntLit 0)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v7»); Lit (IntLit 1)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v7»); Lit (IntLit 2)];
                                   Con (SOME (Short «[]»)) []]]]])
                      (Con (SOME (Long «explorerProg» (Short «If_4»)))
                         [Var (Short «v7»);
                          Con (SOME (Long «explorerProg» (Short «Op_2»)))
                            [Var (Short «v7»);
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                  [Var (Short «v7»);
                                   Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v7»); Lit (IntLit 0)];
                                   Con (SOME (Short «[]»)) []]]]; Var (Short «v3»);
                          Con (SOME (Long «explorerProg» (Short «If_4»)))
                            [Var (Short «v7»);
                             Con (SOME (Long «explorerProg» (Short «Op_2»)))
                               [Var (Short «v7»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Lesseq»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                     [Var (Short «v7»);
                                      Con (SOME (Long «explorerProg» (Short «Memop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Length»))) []];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                           [Var (Short «v7»); Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                        [Var (Short «v7»);
                                         Con (SOME (Long «explorerProg» (Short «Intop»)))
                                           [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                              [Var (Short «v7»); Lit (IntLit 2)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                                 [Var (Short «v7»); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]];
                                      Con (SOME (Short «[]»)) []]]];
                             Con (SOME (Long «explorerProg» (Short «Op_2»)))
                               [Var (Short «v7»);
                                Con (SOME (Long «explorerProg» (Short «Memop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Copyword»)))
                                     [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v7»); Lit (IntLit 0)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                        [Var (Short «v7»); Lit (IntLit 1)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                           [Var (Short «v7»); Lit (IntLit 2)];
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                              [Var (Short «v7»); Lit (IntLit 3)];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                                 [Var (Short «v7»); Lit (IntLit 4)]; Con (SOME (Short «[]»)) []]]]]]];
                             Var (Short «v3»)]]))
                   (Let (SOME «v1») (If (Var (Short «v5»)) (Lit (IntLit 2)) (Lit (IntLit 4)))
                      (Con (SOME (Long «explorerProg» (Short «If_4»)))
                         [Var (Short «v7»);
                          Con (SOME (Long «explorerProg» (Short «Op_2»)))
                            [Var (Short «v7»);
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                  [Var (Short «v7»);
                                   Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                   Con (SOME (Short «[]»)) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                     [Var (Short «v7»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                                   Con (SOME (Short «[]»)) []]]]; Var (Short «v3»);
                          Con (SOME (Long «explorerProg» (Short «If_4»)))
                            [Var (Short «v7»);
                             Con (SOME (Long «explorerProg» (Short «Op_2»)))
                               [Var (Short «v7»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                     [Var (Short «v7»);
                                      Con (SOME (Long «explorerProg» (Short «Intop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                      Con (SOME (Short «[]»)) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                        [Var (Short «v7»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 2)]];
                                      Con (SOME (Short «[]»)) []]]]; Var (Short «v3»);
                             Con (SOME (Long «explorerProg» (Short «If_4»)))
                               [Var (Short «v7»);
                                Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                  [Var (Short «v7»);
                                   Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Lesseq»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                        [Var (Short «v7»); Var (Short «v4»);
                                         Con (SOME (Short «::»))
                                           [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                              [Var (Short «v7»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                           [Var (Short «v7»);
                                            Con (SOME (Long «explorerProg» (Short «Intop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                                 [Var (Short «v7»);
                                                  App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                                               Con (SOME (Short «::»))
                                                 [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                                    [Var (Short «v7»);
                                                     App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 2)]];
                                                  Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]]];
                                Var (Short «v2»); Var (Short «v3»)]]]))))))) -/
def flat_to_clos_copyword_checked_v : v :=
  Closure (merge_env from_flatProg_env_4 (merge_env from_closProg_env_147 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Fun (implode (lit "v5"))
        (Let (some (implode (lit "v4")))
          (If (Ident («namespace».Short (implode (lit "v6"))))
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Length")))))
                  []])
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthblock")))))
                  []]))
          (Let (some (implode (lit "v3")))
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
              [Ident («namespace».Short (implode (lit "v7"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v7"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Cons_1")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]])
            (Let (some (implode (lit "v2")))
              (If (Ident («namespace».Short (implode (lit "v5"))))
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v7"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Copyword")))))
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Ident («namespace».Short (implode (lit "v7"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Con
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
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Ident («namespace».Short (implode (lit "v3"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Con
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
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v7"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Memop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Length")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Con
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
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Lit (IntLit (int_of_num 0))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Memop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Copyword")))))
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Lit (IntLit (int_of_num 4))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                        Ident («namespace».Short (implode (lit "v3")))]]))
              (Let (some (implode (lit "v1")))
                (If (Ident («namespace».Short (implode (lit "v5")))) (Lit (IntLit (int_of_num 2)))
                  (Lit (IntLit (int_of_num 4))))
                (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Ident («namespace».Short (implode (lit "v7"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Con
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
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v7"))),
                                    App (Arith ast.Sub IntT)
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Ident («namespace».Short (implode (lit "v3"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Con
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
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v7"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        App (Arith ast.Sub IntT)
                                          [Ident («namespace».Short (implode (lit "v1"))),
                                            Lit (IntLit (int_of_num 2))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Ident («namespace».Short (implode (lit "v3"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Con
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
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Ident («namespace».Short (implode (lit "v4"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Ident («namespace».Short (implode (lit "v1")))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_2")))))
                                          [Ident («namespace».Short (implode (lit "v7"))),
                                            Con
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
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    App (Arith ast.Sub IntT)
                                                      [Ident («namespace».Short (implode (lit "v1"))),
                                                        Lit (IntLit (int_of_num 1))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_3")))))
                                                      [Ident («namespace».Short (implode (lit "v7"))),
                                                        App (Arith ast.Sub IntT)
                                                          [Ident («namespace».Short (implode (lit "v1"))),
                                                            Lit (IntLit (int_of_num 2))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v3")))]]])))))))

/- HOL4: from_flatProg_env_5 = write «flat_to_clos_copyword_checked» flat_to_clos_copyword_checked_v from_flatProg_env_4 -/
def from_flatProg_env_5 : sem_env v :=
  write (implode (lit "flat_to_clos_copyword_checked")) flat_to_clos_copyword_checked_v from_flatProg_env_4

/- HOL4: flat_to_clos_compile_lit_v =
  Closure (merge_env from_flatProg_env_5 (merge_env from_closProg_env_147 init_env)) «v8»
    (Fun «v7»
       (Con (SOME (Long «explorerProg» (Short «Op_2»)))
          [Var (Short «v8»);
           Mat (Var (Short «v7»))
             [(Pcon (SOME (Long «Ast» (Short «Intlit»))) [Pvar «v1»],
               Con (SOME (Long «explorerProg» (Short «Intop»)))
                 [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v1»)]]);
              (Pcon (SOME (Long «Ast» (Short «Char»))) [Pvar «v2»],
               Con (SOME (Long «explorerProg» (Short «Intop»)))
                 [Con (SOME (Long «explorerProg» (Short «Const_2»))) [App (FromTo CharT IntT) [Var (Short «v2»)]]]);
              (Pcon (SOME (Long «Ast» (Short «Strlit»))) [Pvar «v3»],
               Con (SOME (Long «explorerProg» (Short «Blockop»)))
                 [Con (SOME (Long «explorerProg» (Short «Constant»)))
                    [Con (SOME (Long «explorerProg» (Short «Conststr»))) [Var (Short «v3»)]]]);
              (Pcon (SOME (Long «Ast» (Short «Word8»))) [Pvar «v4»],
               Con (SOME (Long «explorerProg» (Short «Intop»)))
                 [Con (SOME (Long «explorerProg» (Short «Const_2»))) [App (FromTo (WordT W8) IntT) [Var (Short «v4»)]]]);
              (Pcon (SOME (Long «Ast» (Short «Word64»))) [Pvar «v5»],
               Con (SOME (Long «explorerProg» (Short «Blockop»)))
                 [Con (SOME (Long «explorerProg» (Short «Constant»)))
                    [Con (SOME (Long «explorerProg» (Short «Constword64»))) [Var (Short «v5»)]]]);
              (Pcon (SOME (Long «Ast» (Short «Float64»))) [Pvar «v6»],
               Con (SOME (Long «explorerProg» (Short «Blockop»)))
                 [Con (SOME (Long «explorerProg» (Short «Constant»)))
                    [Con (SOME (Long «explorerProg» (Short «Constword64»))) [Var (Short «v6»)]]])];
           Con (SOME (Short «[]»)) []])) -/
def flat_to_clos_compile_lit_v : v :=
  Closure (merge_env from_flatProg_env_5 (merge_env from_closProg_env_147 init_env)) (implode (lit "v8"))
    (Fun (implode (lit "v7"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
        [Ident («namespace».Short (implode (lit "v8"))),
          Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                      [Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                  [Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                      [App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v2")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                  [Pvar (implode (lit "v3"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constant")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Conststr")))))
                          [Ident («namespace».Short (implode (lit "v3")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                  [Pvar (implode (lit "v4"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                      [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v4")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                  [Pvar (implode (lit "v5"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constant")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Constword64")))))
                          [Ident («namespace».Short (implode (lit "v5")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                  [Pvar (implode (lit "v6"))],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constant")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Constword64")))))
                          [Ident («namespace».Short (implode (lit "v6")))]]])],
          Con (some («namespace».Short (implode (lit "[]")))) []]))

/- HOL4: from_flatProg_env_6 = write «flat_to_clos_compile_lit» flat_to_clos_compile_lit_v from_flatProg_env_5 -/
def from_flatProg_env_6 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_lit")) flat_to_clos_compile_lit_v from_flatProg_env_5

/- HOL4: backend_common_runtime_ctor_tag_v =
  Closure (merge_env from_flatProg_env_6 (merge_env from_closProg_env_147 init_env)) «v1»
    (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 10)]) (Var (Short «v1»))
       (App (Arith Add IntT)
          [App (Arith Mul IntT) [Lit (IntLit 2); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 10)]];
           Lit (IntLit 11)])) -/
def backend_common_runtime_ctor_tag_v : v :=
  Closure (merge_env from_flatProg_env_6 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (If (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 10))])
      (Ident («namespace».Short (implode (lit "v1"))))
      (App (Arith ast.Add IntT)
        [App (Arith ast.Mul IntT)
            [Lit (IntLit (int_of_num 2)),
              App (Arith ast.Sub IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 10))]],
          Lit (IntLit (int_of_num 11))]))

/- HOL4: from_flatProg_env_7 =
  write «backend_common_runtime_ctor_tag» backend_common_runtime_ctor_tag_v from_flatProg_env_6 -/
def from_flatProg_env_7 : sem_env v :=
  write (implode (lit "backend_common_runtime_ctor_tag")) backend_common_runtime_ctor_tag_v from_flatProg_env_6

/- HOL4: flatlang_encode_ctor_tag_v =
  Closure (merge_env from_flatProg_env_7 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],App Opapp [Var (Short «backend_common_runtime_exn_tag»); Var (Short «v2»)]);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            App Opapp [Var (Short «backend_common_runtime_ctor_tag»); Var (Short «v2»)])])) -/
def flatlang_encode_ctor_tag_v : v :=
  Closure (merge_env from_flatProg_env_7 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            App Opapp
              [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                Ident («namespace».Short (implode (lit "v2")))]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [Ident («namespace».Short (implode (lit "backend_common_runtime_ctor_tag"))),
                Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: from_flatProg_env_8 = write «flatlang_encode_ctor_tag» flatlang_encode_ctor_tag_v from_flatProg_env_7 -/
def from_flatProg_env_8 : sem_env v :=
  write (implode (lit "flatlang_encode_ctor_tag")) flatlang_encode_ctor_tag_v from_flatProg_env_7

/- HOL4: flat_to_clos_dest_constant_v =
  Closure (merge_env from_flatProg_env_8 (merge_env from_closProg_env_147 init_env)) «v31»
    (Mat (Var (Short «v31»))
       [(Pcon (SOME (Long «explorerProg» (Short «Op_2»)))
           [Pvar «v8»;
            Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v7»]]; Pcon (SOME (Short «[]»)) []],
         Con (SOME (Short «Some»)) [Var (Short «v7»)]);
        (Pcon (SOME (Long «explorerProg» (Short «Op_2»)))
           [Pvar «v17»;
            Pcon (SOME (Long «explorerProg» (Short «Intop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v16»]]; Pcon (SOME (Short «[]»)) []],
         Con (SOME (Short «Some»)) [Con (SOME (Long «explorerProg» (Short «Constint»))) [Var (Short «v16»)]]);
        (Pcon (SOME (Long «explorerProg» (Short «Op_2»)))
           [Pvar «v26»;
            Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
              [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v25»]]; Pcon (SOME (Short «[]»)) []],
         Con (SOME (Short «Some»))
           [Con (SOME (Long «explorerProg» (Short «Constcons»))) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]);
        (Pvar «v30»,Con (SOME (Short «None»)) [])]) -/
def flat_to_clos_dest_constant_v : v :=
  Closure (merge_env from_flatProg_env_8 (merge_env from_closProg_env_147 init_env)) (implode (lit "v31"))
    (Mat (Ident («namespace».Short (implode (lit "v31"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
            [Pvar (implode (lit "v8")),
              Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                    [Pvar (implode (lit "v7"))]],
              Pcon (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v7")))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
            [Pvar (implode (lit "v17")),
              Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                    [Pvar (implode (lit "v16"))]],
              Pcon (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                [Ident («namespace».Short (implode (lit "v16")))]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
            [Pvar (implode (lit "v26")),
              Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Pvar (implode (lit "v25"))]],
              Pcon (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                [Ident («namespace».Short (implode (lit "v25"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pvar (implode (lit "v30")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_flatProg_env_9 = write «flat_to_clos_dest_constant» flat_to_clos_dest_constant_v from_flatProg_env_8 -/
def from_flatProg_env_9 : sem_env v :=
  write (implode (lit "flat_to_clos_dest_constant")) flat_to_clos_dest_constant_v from_flatProg_env_8

/- HOL4: flat_to_clos_dest_constants_v =
  Recclosure (merge_env from_flatProg_env_9 (merge_env from_closProg_env_147 init_env))
    [(«flat_to_clos_dest_constants»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (App Opapp [Var (Short «flat_to_clos_dest_constant»); Var (Short «v4»)])
            [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
             (Pcon (SOME (Short «Some»)) [Pvar «v2»],
              Mat (App Opapp [Var (Short «flat_to_clos_dest_constants»); Var (Short «v3»)])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])])]
    «flat_to_clos_dest_constants» -/
def flat_to_clos_dest_constants_v : v :=
  Recclosure (merge_env from_flatProg_env_9 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "flat_to_clos_dest_constants"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Some"))))
                [Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat
                (App Opapp
                  [Ident («namespace».Short (implode (lit "flat_to_clos_dest_constant"))),
                    Ident («namespace».Short (implode (lit "v4")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Con (some («namespace».Short (implode (lit "None")))) []),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                    Mat
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_clos_dest_constants"))),
                          Ident («namespace».Short (implode (lit "v3")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])])])])]
    (implode (lit "flat_to_clos_dest_constants"))

/- HOL4: from_flatProg_env_10 = write «flat_to_clos_dest_constants» flat_to_clos_dest_constants_v from_flatProg_env_9 -/
def from_flatProg_env_10 : sem_env v :=
  write (implode (lit "flat_to_clos_dest_constants")) flat_to_clos_dest_constants_v from_flatProg_env_9

/- HOL4: flat_to_clos_smartcons_v =
  Closure (merge_env from_flatProg_env_10 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v4»)])
             (Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v2»);
                 Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Var (Short «v3»)]]; Con (SOME (Short «[]»)) []])
             (Mat (App Opapp [Var (Short «flat_to_clos_dest_constants»); Var (Short «v4»)])
                [(Pcon (SOME (Short «None»)) [],
                  Con (SOME (Long «explorerProg» (Short «Op_2»)))
                    [Var (Short «v2»);
                     Con (SOME (Long «explorerProg» (Short «Blockop»)))
                       [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [Var (Short «v3»)]]; Var (Short «v4»)]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con (SOME (Long «explorerProg» (Short «Op_2»)))
                    [Var (Short «v2»);
                     Con (SOME (Long «explorerProg» (Short «Blockop»)))
                       [Con (SOME (Long «explorerProg» (Short «Constant»)))
                          [Con (SOME (Long «explorerProg» (Short «Constcons»)))
                             [Var (Short «v3»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v1»)]]]];
                     Con (SOME (Short «[]»)) []])])))) -/
def flat_to_clos_smartcons_v : v :=
  Closure (merge_env from_flatProg_env_10 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (If
          (App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
              Ident («namespace».Short (implode (lit "v4")))])
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                    [Ident («namespace».Short (implode (lit "v3")))]],
              Con (some («namespace».Short (implode (lit "[]")))) []])
          (Mat
            (App Opapp
              [Ident («namespace».Short (implode (lit "flat_to_clos_dest_constants"))),
                Ident («namespace».Short (implode (lit "v4")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Cons_1")))))
                          [Ident («namespace».Short (implode (lit "v3")))]],
                    Ident («namespace».Short (implode (lit "v4")))]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Constant")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Constcons")))))
                              [Ident («namespace».Short (implode (lit "v3"))),
                                App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "rev")))),
                                    Ident («namespace».Short (implode (lit "v1")))]]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []])]))))

/- HOL4: from_flatProg_env_11 = write «flat_to_clos_smartcons» flat_to_clos_smartcons_v from_flatProg_env_10 -/
def from_flatProg_env_11 : sem_env v :=
  write (implode (lit "flat_to_clos_smartcons")) flat_to_clos_smartcons_v from_flatProg_env_10

/- HOL4: indexedlists_findi_v =
  Recclosure (merge_env from_flatProg_env_11 (merge_env from_closProg_env_147 init_env))
    [(«indexedlists_findi»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Equality [Var (Short «v4»); Var (Short «v2»)]) (Lit (IntLit 0))
               (App (Arith Add IntT)
                  [Lit (IntLit 1);
                   App Opapp [App Opapp [Var (Short «indexedlists_findi»); Var (Short «v4»)]; Var (Short «v1»)]]))]))]
    «indexedlists_findi» -/
def indexedlists_findi_v : v :=
  Recclosure (merge_env from_flatProg_env_11 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "indexedlists_findi"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))])
                  (Lit (IntLit (int_of_num 0)))
                  (App (Arith ast.Add IntT)
                    [Lit (IntLit (int_of_num 1)),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "indexedlists_findi"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]]))]))]
    (implode (lit "indexedlists_findi"))

/- HOL4: from_flatProg_env_12 = write «indexedlists_findi» indexedlists_findi_v from_flatProg_env_11 -/
def from_flatProg_env_12 : sem_env v :=
  write (implode (lit "indexedlists_findi")) indexedlists_findi_v from_flatProg_env_11

/- HOL4: NUM div_tag backend_common_div_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_flatProg_env_12 (merge_env from_closProg_env_147 init_env))
      (Lit (IntLit 2)) (build_state (refs ++ refs') po') backend_common_div_tag_v ∧
    (no_change_refs (Lit (IntLit 2)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_div_tag_v : v := (HOL.Aux.specPick fun x => NUM div_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_flatProg_env_12 (merge_env from_closProg_env_147 init_env))
          (Lit (IntLit (int_of_num 2))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 2))) → refs' = [])).val

/- HOL4: from_flatProg_env_13 = write «backend_common_div_tag» backend_common_div_tag_v from_flatProg_env_12 -/
def from_flatProg_env_13 : sem_env v :=
  write (implode (lit "backend_common_div_tag")) backend_common_div_tag_v from_flatProg_env_12

/- HOL4: flat_to_clos_compile_sign_differs_v =
  Closure (merge_env from_flatProg_env_13 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «explorerProg» (Short «If_4»)))
          [Var (Short «v2»);
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Var (Short «v2»);
              Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                      [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Var (Short «v2»);
              Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Greatereq»))) []];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Var (Short «v2»);
              Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                    Con (SOME (Short «[]»)) []]]]])) -/
def flat_to_clos_compile_sign_differs_v : v :=
  Closure (merge_env from_flatProg_env_13 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
        [Ident («namespace».Short (implode (lit "v2"))),
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                    []],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Greatereq")))))
                    []],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                    []],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Const_2")))))
                            [Lit (IntLit (int_of_num 0))]],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: from_flatProg_env_14 =
  write «flat_to_clos_compile_sign_differs» flat_to_clos_compile_sign_differs_v from_flatProg_env_13 -/
def from_flatProg_env_14 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_sign_differs")) flat_to_clos_compile_sign_differs_v from_flatProg_env_13

/- HOL4: flat_to_clos_compile_quot_v =
  Closure (merge_env from_flatProg_env_14 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «explorerProg» (Short «Let_3»)))
          [Var (Short «v2»);
           Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v2»);
                 Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Mod»))) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                         [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                       Con (SOME (Short «[]»)) []]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Div_2»))) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                            [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                          Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []]];
           Con (SOME (Long «explorerProg» (Short «If_4»)))
             [Var (Short «v2»);
              Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v2»);
                 Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v2»);
                          Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                          Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
              Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 1)];
              Con (SOME (Long «explorerProg» (Short «If_4»)))
                [Var (Short «v2»);
                 App Opapp
                   [App Opapp [Var (Short «flat_to_clos_compile_sign_differs»); Var (Short «v2»)];
                    App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 2)]];
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 1)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                            [Var (Short «v2»);
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 1)]];
                             Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 1)]]]])) -/
def flat_to_clos_compile_quot_v : v :=
  Closure (merge_env from_flatProg_env_14 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
        [Ident («namespace».Short (implode (lit "v2"))),
          Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Div_2")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Equal_2")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_clos_compile_sign_differs"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Add_2")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 1))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))]]]]))

/- HOL4: from_flatProg_env_15 = write «flat_to_clos_compile_quot» flat_to_clos_compile_quot_v from_flatProg_env_14 -/
def from_flatProg_env_15 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_quot")) flat_to_clos_compile_quot_v from_flatProg_env_14

/- HOL4: flat_to_clos_compile_rem_v =
  Closure (merge_env from_flatProg_env_15 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «explorerProg» (Short «Let_3»)))
          [Var (Short «v2»);
           Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v2»);
                 Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Mod»))) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                         [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                       Con (SOME (Short «[]»)) []]]]; Con (SOME (Short «[]»)) []];
           Con (SOME (Long «explorerProg» (Short «If_4»)))
             [Var (Short «v2»);
              Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v2»);
                 Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v2»);
                          Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                          Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
              Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)];
              Con (SOME (Long «explorerProg» (Short «If_4»)))
                [Var (Short «v2»);
                 App Opapp
                   [App Opapp [Var (Short «flat_to_clos_compile_sign_differs»); Var (Short «v2»)];
                    App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Sub_2»))) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                         [Var (Short «v2»); App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)];
                          Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)]]]])) -/
def flat_to_clos_compile_rem_v : v :=
  Closure (merge_env from_flatProg_env_15 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
        [Ident («namespace».Short (implode (lit "v2"))),
          Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
            [Ident («namespace».Short (implode (lit "v2"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Equal_2")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_clos_compile_sign_differs"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Sub_2")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))]]]]))

/- HOL4: from_flatProg_env_16 = write «flat_to_clos_compile_rem» flat_to_clos_compile_rem_v from_flatProg_env_15 -/
def from_flatProg_env_16 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_rem")) flat_to_clos_compile_rem_v from_flatProg_env_15

/- HOL4: flat_to_clos_compile_trunc_div_v =
  Closure (merge_env from_flatProg_env_16 (merge_env from_closProg_env_147 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (Fun «v4»
             (Con (SOME (Long «explorerProg» (Short «Let_3»)))
                [Var (Short «v3»); Var (Short «v4»);
                 Con (SOME (Long «explorerProg» (Short «If_4»)))
                   [Var (Short «v3»);
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v3»);
                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v3»); Var (Short «v2»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                               [Var (Short «v3»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                    Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                      [Var (Short «v3»);
                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v3»);
                          Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                               [App Opapp
                                  [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_div_tag»)]]];
                          Con (SOME (Short «[]»)) []]];
                    If (Var (Short «v1»))
                      (App Opapp
                         [App Opapp [Var (Short «flat_to_clos_compile_quot»); Var (Short «v3»)]; Var (Short «v2»)])
                      (App Opapp
                         [App Opapp [Var (Short «flat_to_clos_compile_rem»); Var (Short «v3»)]; Var (Short «v2»)])]])))) -/
def flat_to_clos_compile_trunc_div_v : v :=
  Closure (merge_env from_flatProg_env_16 (merge_env from_closProg_env_147 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (Fun (implode (lit "v4"))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
            [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v4"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Ident («namespace».Short (implode (lit "v3"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Blockop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Equal_2")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Cons_1")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                      Ident («namespace».Short (implode (lit "backend_common_div_tag")))]]],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  If (Ident («namespace».Short (implode (lit "v1"))))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_compile_quot"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_compile_rem"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))])]]))))

/- HOL4: from_flatProg_env_17 =
  write «flat_to_clos_compile_trunc_div» flat_to_clos_compile_trunc_div_v from_flatProg_env_16 -/
def from_flatProg_env_17 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_trunc_div")) flat_to_clos_compile_trunc_div_v from_flatProg_env_16

/- HOL4: <pretty text omitted: 127071 term nodes> -/
def flat_to_clos_compile_shift_v : v :=
  Closure (merge_env from_flatProg_env_17 (merge_env from_closProg_env_147 init_env)) (implode (lit "v83"))
    (Fun (implode (lit "v84"))
      (Fun (implode (lit "v82"))
        (Fun (implode (lit "v85"))
          (Mat (Ident («namespace».Short (implode (lit "v85"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v83"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Wordshiftvar")))))
                          [Ident («namespace».Short (implode (lit "v84"))),
                            Ident («namespace».Short (implode (lit "v82")))]],
                    Ident («namespace».Short (implode (lit "v85")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                Mat (Ident («namespace».Short (implode (lit "v81"))))
                  [(Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                          Pvar (implode (lit "v3"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Raise_4")))))
                        [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Handle_2")))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Tick_4")))))
                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_4")))))
                        [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                          Pvar (implode (lit "v17"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                        [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                          Pvar (implode (lit "v21"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                        [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                          Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec_1")))))
                        [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                          Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v83"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordshiftvar")))))
                                [Ident («namespace».Short (implode (lit "v84"))),
                                  Ident («namespace».Short (implode (lit "v82")))]],
                          Ident («namespace».Short (implode (lit "v85")))]),
                    (Pcon
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                      Mat (Ident («namespace».Short (implode (lit "v80"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v83"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Wordop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Wordshiftvar")))))
                                      [Ident («namespace».Short (implode (lit "v84"))),
                                        Ident («namespace».Short (implode (lit "v82")))]],
                                Ident («namespace».Short (implode (lit "v85")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                            Mat (Ident («namespace».Short (implode (lit "v75"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Mat (Ident («namespace».Short (implode (lit "v77"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat (Ident («namespace».Short (implode (lit "v84"))))
                                          [(Pcon
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "W8")))))
                                                [],
                                              Mat (Ident («namespace».Short (implode (lit "v78"))))
                                                [(Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Label")))))
                                                      [Pvar (implode (lit "v35"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Ffi")))))
                                                      [Pvar (implode (lit "v36"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Pvar (implode (lit "v40"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v40"))))
                                                      [(Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Const_2")))))
                                                            [Pvar (implode (lit "v37"))],
                                                          If
                                                            (Log Andalso
                                                              (App (Test (Compare Leq) IntT)
                                                                [Lit (IntLit (int_of_num 0)),
                                                                  Ident («namespace».Short (implode (lit "v37")))])
                                                              (App (Test (Compare Lt) IntT)
                                                                [Ident («namespace».Short (implode (lit "v37"))),
                                                                  Lit (IntLit (int_of_num 256))]))
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Op_2")))))
                                                              [Ident («namespace».Short (implode (lit "v83"))),
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Wordop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Wordshift")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short (implode (lit "W8")))))
                                                                          [],
                                                                        Ident («namespace».Short (implode (lit "v82"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v37")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v76"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]])
                                                            (Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Op_2")))))
                                                              [Ident («namespace».Short (implode (lit "v83"))),
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Wordop")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Wordshiftvar")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short (implode (lit "W8")))))
                                                                          [],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v82")))]],
                                                                Ident («namespace».Short (implode (lit "v85")))])),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Add_2")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Sub_2")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Mult")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Div_2")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Mod")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Less_2")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Lesseq")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Greater_1")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Greatereq")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Issmallnum")))))
                                                            [Pvar (implode (lit "v38"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Smallnum")))))
                                                            [Pvar (implode (lit "v39"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))])]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Wordop")))))
                                                      [Pvar (implode (lit "v41"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Pvar (implode (lit "v42"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Globop")))))
                                                      [Pvar (implode (lit "v43"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Memop")))))
                                                      [Pvar (implode (lit "v44"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Install")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Thunkop")))))
                                                      [Pvar (implode (lit "v45"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))])]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "W64")))))
                                                [],
                                              Mat (Ident («namespace».Short (implode (lit "v78"))))
                                                [(Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Label")))))
                                                      [Pvar (implode (lit "v46"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Ffi")))))
                                                      [Pvar (implode (lit "v47"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Pvar (implode (lit "v48"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Wordop")))))
                                                      [Pvar (implode (lit "v49"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Pvar (implode (lit "v67"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v67"))))
                                                      [(Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Cons_1")))))
                                                            [Pvar (implode (lit "v50"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Elemat")))))
                                                            [Pvar (implode (lit "v51"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Tagleneq_1")))))
                                                            [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Leneq_1")))))
                                                            [Pvar (implode (lit "v54"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Tageq")))))
                                                            [Pvar (implode (lit "v55"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Lengthblock")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Booltest")))))
                                                            [Pvar (implode (lit "v56"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Boolnot")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Boundscheckblock")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Consextend")))))
                                                            [Pvar (implode (lit "v57"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Fromlist")))))
                                                            [Pvar (implode (lit "v58"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Listappend")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Constant")))))
                                                            [Pvar (implode (lit "v64"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v64"))))
                                                            [(Pcon
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Constcons")))))
                                                                  [Pvar (implode (lit "v60")),
                                                                    Pvar (implode (lit "v59"))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Ident («namespace».Short (implode (lit "v83"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Wordop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Wordshiftvar")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v84"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v82")))]],
                                                                    Ident («namespace».Short (implode (lit "v85")))]),
                                                              (Pcon
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Constint")))))
                                                                  [Pvar (implode (lit "v61"))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Ident («namespace».Short (implode (lit "v83"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Wordop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Wordshiftvar")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v84"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v82")))]],
                                                                    Ident («namespace».Short (implode (lit "v85")))]),
                                                              (Pcon
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Conststr")))))
                                                                  [Pvar (implode (lit "v62"))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Ident («namespace».Short (implode (lit "v83"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Wordop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Wordshiftvar")))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v84"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v82")))]],
                                                                    Ident («namespace».Short (implode (lit "v85")))]),
                                                              (Pcon
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "Constword64")))))
                                                                  [Pvar (implode (lit "v63"))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Op_2")))))
                                                                  [Ident («namespace».Short (implode (lit "v83"))),
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Wordop")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Wordshift")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "W64")))))
                                                                              [],
                                                                            Ident
                                                                              («namespace».Short (implode (lit "v82"))),
                                                                            App (FromTo (WordT W64) IntT)
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v63")))]]],
                                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                                      [Ident («namespace».Short (implode (lit "v76"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "[]"))))
                                                                          []]])]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Equal_2")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Polycompare")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Ptrequal")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Equalconst")))))
                                                            [Pvar (implode (lit "v65"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Build")))))
                                                            [Pvar (implode (lit "v66"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Ident («namespace».Short (implode (lit "v83"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Wordop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Wordshiftvar")))))
                                                                    [Ident («namespace».Short (implode (lit "v84"))),
                                                                      Ident («namespace».Short (implode (lit "v82")))]],
                                                              Ident («namespace».Short (implode (lit "v85")))])]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Globop")))))
                                                      [Pvar (implode (lit "v68"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Memop")))))
                                                      [Pvar (implode (lit "v69"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Install")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Thunkop")))))
                                                      [Pvar (implode (lit "v70"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Op_2")))))
                                                      [Ident («namespace».Short (implode (lit "v83"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Wordop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Wordshiftvar")))))
                                                              [Ident («namespace».Short (implode (lit "v84"))),
                                                                Ident («namespace».Short (implode (lit "v82")))]],
                                                        Ident («namespace».Short (implode (lit "v85")))])])]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_2")))))
                                          [Ident («namespace».Short (implode (lit "v83"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Wordop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Wordshiftvar")))))
                                                  [Ident («namespace».Short (implode (lit "v84"))),
                                                    Ident («namespace».Short (implode (lit "v82")))]],
                                            Ident («namespace».Short (implode (lit "v85")))])]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Op_2")))))
                                    [Ident («namespace».Short (implode (lit "v83"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Wordop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Wordshiftvar")))))
                                            [Ident («namespace».Short (implode (lit "v84"))),
                                              Ident («namespace».Short (implode (lit "v82")))]],
                                      Ident («namespace».Short (implode (lit "v85")))])])])])]))))

/- HOL4: from_flatProg_env_18 = write «flat_to_clos_compile_shift» flat_to_clos_compile_shift_v from_flatProg_env_17 -/
def from_flatProg_env_18 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_shift")) flat_to_clos_compile_shift_v from_flatProg_env_17

/- HOL4: flat_to_clos_compile_arith_v =
  Closure (merge_env from_flatProg_env_18 (merge_env from_closProg_env_147 init_env)) «v12»
    (Fun «v11»
       (Fun «v13»
          (Fun «v14»
             (Mat (Var (Short «v13»))
                [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],
                  Con (SOME (Long «explorerProg» (Short «Op_2»)))
                    [Var (Short «v12»);
                     Con (SOME (Long «explorerProg» (Short «Blockop»)))
                       [Con (SOME (Long «explorerProg» (Short «Boolnot»))) []]; Var (Short «v14»)]);
                 (Pcon (SOME (Long «Ast» (Short «Intt»))) [],
                  Mat (Var (Short «v11»))
                    [(Pcon (SOME (Long «Ast» (Short «Add»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Intop»)))
                           [Con (SOME (Long «explorerProg» (Short «Add_2»))) []]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Sub»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Intop»)))
                           [Con (SOME (Long «explorerProg» (Short «Sub_2»))) []]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Mul»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Intop»)))
                           [Con (SOME (Long «explorerProg» (Short «Mult»))) []]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Div_1»))) [Pvar «v1»],
                      Mat (Var (Short «v1»))
                        [(Pcon (SOME (Long «Ast» (Short «Towardszero»))) [],
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «flat_to_clos_compile_trunc_div»); Var (Short «v12»)];
                                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Lit (IntLit 0)];
                             Var (Short «v14»)]);
                         (Pcon (SOME (Long «Ast» (Short «Rounddown»))) [],
                          Con (SOME (Long «explorerProg» (Short «Let_3»)))
                            [Var (Short «v12»); Var (Short «v14»);
                             Con (SOME (Long «explorerProg» (Short «If_4»)))
                               [Var (Short «v12»);
                                Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                  [Var (Short «v12»);
                                   Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                        [Var (Short «v12»); Lit (IntLit 0)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                           [Var (Short «v12»);
                                            Con (SOME (Long «explorerProg» (Short «Intop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                  [Var (Short «v12»);
                                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                     [Var (Short «v12»);
                                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                                           [App Opapp
                                              [Var (Short «backend_common_runtime_exn_tag»);
                                               Var (Short «backend_common_div_tag»)]]]; Con (SOME (Short «[]»)) []]];
                                Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                  [Var (Short «v12»);
                                   Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Div_2»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                        [Var (Short «v12»); Lit (IntLit 0)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                           [Var (Short «v12»); Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]]])]);
                     (Pcon (SOME (Long «Ast» (Short «Mod»))) [Pvar «v2»],
                      Mat (Var (Short «v2»))
                        [(Pcon (SOME (Long «Ast» (Short «Towardszero»))) [],
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «flat_to_clos_compile_trunc_div»); Var (Short «v12»)];
                                   App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Lit (IntLit 0)];
                             Var (Short «v14»)]);
                         (Pcon (SOME (Long «Ast» (Short «Rounddown»))) [],
                          Con (SOME (Long «explorerProg» (Short «Let_3»)))
                            [Var (Short «v12»); Var (Short «v14»);
                             Con (SOME (Long «explorerProg» (Short «If_4»)))
                               [Var (Short «v12»);
                                Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                  [Var (Short «v12»);
                                   Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                        [Var (Short «v12»); Lit (IntLit 0)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                           [Var (Short «v12»);
                                            Con (SOME (Long «explorerProg» (Short «Intop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                            Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]]];
                                Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                  [Var (Short «v12»);
                                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                     [Var (Short «v12»);
                                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                                           [App Opapp
                                              [Var (Short «backend_common_runtime_exn_tag»);
                                               Var (Short «backend_common_div_tag»)]]]; Con (SOME (Short «[]»)) []]];
                                Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                  [Var (Short «v12»);
                                   Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Mod»))) []];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                        [Var (Short «v12»); Lit (IntLit 0)];
                                      Con (SOME (Short «::»))
                                        [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                           [Var (Short «v12»); Lit (IntLit 1)]; Con (SOME (Short «[]»)) []]]]]])]);
                     (Pcon (SOME (Long «Ast» (Short «Neg»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «And»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Xor»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Or»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Not»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Absolute»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Sqrt»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Fma»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Shift»))) [Pvar «v3»],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]])]);
                 (Pcon (SOME (Long «Ast» (Short «Chart»))) [],
                  Con (SOME (Long «explorerProg» (Short «Let_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                     Con (SOME (Long «explorerProg» (Short «Var_3»)))
                       [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                 (Pcon (SOME (Long «Ast» (Short «Strt»))) [],
                  Con (SOME (Long «explorerProg» (Short «Let_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                     Con (SOME (Long «explorerProg» (Short «Var_3»)))
                       [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                 (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v7»],
                  Mat (Var (Short «v11»))
                    [(Pcon (SOME (Long «Ast» (Short «Add»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Wordopw»)))
                              [Var (Short «v7»); Con (SOME (Long «explorerProg» (Short «Add_1»))) []]];
                         Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Sub»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Wordopw»)))
                              [Var (Short «v7»); Con (SOME (Long «explorerProg» (Short «Sub_1»))) []]];
                         Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Mul»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Div_1»))) [Pvar «v4»],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Mod»))) [Pvar «v5»],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Neg»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «And»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Wordopw»)))
                              [Var (Short «v7»); Con (SOME (Long «explorerProg» (Short «Andw»))) []]];
                         Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Xor»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Wordopw»)))
                              [Var (Short «v7»); Con (SOME (Long «explorerProg» (Short «Xor_1»))) []]];
                         Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Or»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Wordopw»)))
                              [Var (Short «v7»); Con (SOME (Long «explorerProg» (Short «Orw»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Not»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Absolute»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Sqrt»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Fma»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Shift»))) [Pvar «v6»],
                      App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «flat_to_clos_compile_shift»); Var (Short «v12»)];
                               Var (Short «v7»)]; Var (Short «v6»)]; Var (Short «v14»)])]);
                 (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],
                  Mat (Var (Short «v11»))
                    [(Pcon (SOME (Long «Ast» (Short «Add»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_bop»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_add»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Sub»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_bop»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_sub»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Mul»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_bop»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_mul»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Div_1»))) [Pvar «v8»],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_bop»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_div»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Mod»))) [Pvar «v9»],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Neg»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_uop»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_neg»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «And»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Xor»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Or»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Not»))) [],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
                     (Pcon (SOME (Long «Ast» (Short «Absolute»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_uop»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_abs»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Sqrt»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_uop»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_sqrt»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Fma»))) [],
                      Con (SOME (Long «explorerProg» (Short «Op_2»)))
                        [Var (Short «v12»);
                         Con (SOME (Long «explorerProg» (Short «Wordop»)))
                           [Con (SOME (Long «explorerProg» (Short «Fp_top»)))
                              [Con (SOME (Long «explorerProg» (Short «Fp_fma»))) []]]; Var (Short «v14»)]);
                     (Pcon (SOME (Long «Ast» (Short «Shift»))) [Pvar «v10»],
                      Con (SOME (Long «explorerProg» (Short «Let_3»)))
                        [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v14»);
                         Con (SOME (Long «explorerProg» (Short «Var_3»)))
                           [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]])])])))) -/
def flat_to_clos_compile_arith_v : v :=
  Closure (merge_env from_flatProg_env_18 (merge_env from_closProg_env_147 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v13"))
        (Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v13"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v12"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Boolnot")))))
                          []],
                    Ident («namespace».Short (implode (lit "v14")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                Mat (Ident («namespace».Short (implode (lit "v11"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Add_2")))))
                                []],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Sub_2")))))
                                []],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Mult")))))
                                []],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Div_1")))))
                        [Pvar (implode (lit "v1"))],
                      Mat (Ident («namespace».Short (implode (lit "v1"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast"))
                                  («namespace».Short (implode (lit "Towardszero")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_to_clos_compile_trunc_div"))),
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        App (Test (Compare Leq) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                    Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v14")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast"))
                                  («namespace».Short (implode (lit "Rounddown")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_3")))))
                              [Ident («namespace».Short (implode (lit "v12"))),
                                Ident («namespace».Short (implode (lit "v14"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Ident («namespace».Short (implode (lit "v12"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Blockop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Equal_2")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_2")))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 0))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Raise_4")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_2")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Blockop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Cons_1")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "backend_common_runtime_exn_tag"))),
                                                        Ident
                                                          («namespace».Short
                                                            (implode (lit "backend_common_div_tag")))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Con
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
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]])]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
                        [Pvar (implode (lit "v2"))],
                      Mat (Ident («namespace».Short (implode (lit "v2"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast"))
                                  («namespace».Short (implode (lit "Towardszero")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_to_clos_compile_trunc_div"))),
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                                    Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v14")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast"))
                                  («namespace».Short (implode (lit "Rounddown")))))
                              [],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_3")))))
                              [Ident («namespace».Short (implode (lit "v12"))),
                                Ident («namespace».Short (implode (lit "v14"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Ident («namespace».Short (implode (lit "v12"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Blockop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Equal_2")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_2")))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 0))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Raise_4")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_2")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Blockop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Cons_1")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "backend_common_runtime_exn_tag"))),
                                                        Ident
                                                          («namespace».Short
                                                            (implode (lit "backend_common_div_tag")))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Con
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
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Lit (IntLit (int_of_num 1))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]])]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xor"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Absolute")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sqrt"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fma"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Shift")))))
                        [Pvar (implode (lit "v3"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]])]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                      [],
                    Ident («namespace».Short (implode (lit "v14"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Lit (IntLit (int_of_num 0))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                      [],
                    Ident («namespace».Short (implode (lit "v14"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Lit (IntLit (int_of_num 0))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                  [Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v11"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordopw")))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Add_1")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordopw")))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Sub_1")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Div_1")))))
                        [Pvar (implode (lit "v4"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
                        [Pvar (implode (lit "v5"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordopw")))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Andw")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xor"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordopw")))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Xor_1")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Wordopw")))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Orw")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Absolute")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sqrt"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fma"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Shift")))))
                        [Pvar (implode (lit "v6"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "flat_to_clos_compile_shift"))),
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v14")))])]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
                Mat (Ident («namespace».Short (implode (lit "v11"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_bop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_add")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_bop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_sub")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_bop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_mul")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Div_1")))))
                        [Pvar (implode (lit "v8"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_bop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_div")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
                        [Pvar (implode (lit "v9"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_uop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_neg")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xor"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Absolute")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_uop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_abs")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sqrt"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_uop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_sqrt")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fma"))))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v12"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Wordop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Fp_top")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fp_fma")))))
                                    []]],
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Shift")))))
                        [Pvar (implode (lit "v10"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Ident («namespace».Short (implode (lit "v14"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Lit (IntLit (int_of_num 0))]])])]))))

/- HOL4: from_flatProg_env_19 = write «flat_to_clos_compile_arith» flat_to_clos_compile_arith_v from_flatProg_env_18 -/
def from_flatProg_env_19 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_arith")) flat_to_clos_compile_arith_v from_flatProg_env_18

/- HOL4: flat_to_clos_compile_unsafe_index_v =
  Closure (merge_env from_flatProg_env_19 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (If
             (Log Orelse
                (App (Test Equal IntT)
                   [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v3»)]; Lit (IntLit 2)])
                (App (Test Equal IntT)
                   [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v3»)]; Lit (IntLit 3)]))
             (App Opapp [Var (Short «v1»); Var (Short «v3»)])
             (Con (SOME (Long «explorerProg» (Short «Let_3»)))
                [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v3»);
                 Con (SOME (Long «explorerProg» (Short «Var_3»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]])))) -/
def flat_to_clos_compile_unsafe_index_v : v :=
  Closure (merge_env from_flatProg_env_19 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (If
          (Log Orelse
            (App (Test ast.Equal IntT)
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Lit (IntLit (int_of_num 2))])
            (App (Test ast.Equal IntT)
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Lit (IntLit (int_of_num 3))]))
          (App Opapp [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v3")))])
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Ident («namespace».Short (implode (lit "v3"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Lit (IntLit (int_of_num 0))]]))))

/- HOL4: from_flatProg_env_20 =
  write «flat_to_clos_compile_unsafe_index» flat_to_clos_compile_unsafe_index_v from_flatProg_env_19 -/
def from_flatProg_env_20 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_unsafe_index")) flat_to_clos_compile_unsafe_index_v from_flatProg_env_19

/- HOL4: flat_to_clos_compile_smallnum_div_v =
  Closure (merge_env from_flatProg_env_20 (merge_env from_closProg_env_147 init_env)) «v3»
    (Fun «v2»
       (Fun «v4»
          (Con (SOME (Long «explorerProg» (Short «Let_3»)))
             [Var (Short «v3»); Var (Short «v4»);
              Con (SOME (Long «explorerProg» (Short «If_4»)))
                [Var (Short «v3»);
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v3»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                         [Con (SOME (Long «explorerProg» (Short «Smallequal»))) []]];
                    If
                      (App (Test Equal IntT)
                         [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]; Lit (IntLit 3)])
                      (Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v3»); Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                               [Var (Short «v3»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                Con (SOME (Short «[]»)) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v3»); Lit (IntLit 1)];
                                Con (SOME (Short «[]»)) []]]])
                      (Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v3»); Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                               [Var (Short «v3»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                                Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]])];
                 Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                   [Var (Short «v3»);
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v3»);
                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                            [App Opapp
                               [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_div_tag»)]]];
                       Con (SOME (Short «[]»)) []]];
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v3»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Smallnum»))) [Var (Short «v2»)]];
                    App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «genlist»));
                          Fun «v1»
                            (Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v3»); Var (Short «v1»)])];
                       App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]]]]]))) -/
def flat_to_clos_compile_smallnum_div_v : v :=
  Closure (merge_env from_flatProg_env_20 (merge_env from_closProg_env_147 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v4"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
          [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v4"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Ident («namespace».Short (implode (lit "v3"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Smallnum")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallequal")))))
                              []]],
                    If
                      (App (Test ast.Equal IntT)
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Lit (IntLit (int_of_num 3))])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]])
                      (Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Op_2")))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Intop")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Const_2")))))
                                        [Lit (IntLit (int_of_num 0))]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "[]")))) []]])],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Cons_1")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                    Ident («namespace».Short (implode (lit "backend_common_div_tag")))]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Smallnum")))))
                          [Ident («namespace».Short (implode (lit "v2")))]],
                    App Opapp
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                            Fun (implode (lit "v1"))
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v1")))])],
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                            Ident («namespace».Short (implode (lit "v4")))]]]]])))

/- HOL4: from_flatProg_env_21 =
  write «flat_to_clos_compile_smallnum_div» flat_to_clos_compile_smallnum_div_v from_flatProg_env_20 -/
def from_flatProg_env_21 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_smallnum_div")) flat_to_clos_compile_smallnum_div_v from_flatProg_env_20

/- HOL4: flat_to_clos_compile_smallnum_arith_v =
  Closure (merge_env from_flatProg_env_21 (merge_env from_closProg_env_147 init_env)) «v5»
    (Fun «v4»
       (Fun «v6»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Long «Ast» (Short «Add»))) [],
               Con (SOME (Long «explorerProg» (Short «Op_2»)))
                 [Var (Short «v5»);
                  Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                       [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]]; Var (Short «v6»)]);
              (Pcon (SOME (Long «Ast» (Short «Sub»))) [],
               Con (SOME (Long «explorerProg» (Short «Op_2»)))
                 [Var (Short «v5»);
                  Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                       [Con (SOME (Long «explorerProg» (Short «Smallsub»))) []]]; Var (Short «v6»)]);
              (Pcon (SOME (Long «Ast» (Short «Mul»))) [],
               Con (SOME (Long «explorerProg» (Short «Op_2»)))
                 [Var (Short «v5»);
                  Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                       [Con (SOME (Long «explorerProg» (Short «Smallmult»))) []]]; Var (Short «v6»)]);
              (Pcon (SOME (Long «Ast» (Short «Div_1»))) [Pvar «v1»],
               Mat (Var (Short «v1»))
                 [(Pcon (SOME (Long «Ast» (Short «Towardszero»))) [],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «flat_to_clos_compile_trunc_div»); Var (Short «v5»)];
                            App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                         If
                           (App (Test Equal IntT)
                              [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 3)])
                           (Lit (IntLit 1)) (Lit (IntLit 0))]; Var (Short «v6»)]);
                  (Pcon (SOME (Long «Ast» (Short «Rounddown»))) [],
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «flat_to_clos_compile_smallnum_div»); Var (Short «v5»)];
                         Con (SOME (Long «explorerProg» (Short «Smalldiv»))) []]; Var (Short «v6»)])]);
              (Pcon (SOME (Long «Ast» (Short «Mod»))) [Pvar «v2»],
               Mat (Var (Short «v2»))
                 [(Pcon (SOME (Long «Ast» (Short «Towardszero»))) [],
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «flat_to_clos_compile_trunc_div»); Var (Short «v5»)];
                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                         If
                           (App (Test Equal IntT)
                              [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]; Lit (IntLit 3)])
                           (Lit (IntLit 1)) (Lit (IntLit 0))]; Var (Short «v6»)]);
                  (Pcon (SOME (Long «Ast» (Short «Rounddown»))) [],
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «flat_to_clos_compile_smallnum_div»); Var (Short «v5»)];
                         Con (SOME (Long «explorerProg» (Short «Smallmod»))) []]; Var (Short «v6»)])]);
              (Pcon (SOME (Long «Ast» (Short «Neg»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «And»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «Xor»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «Or»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «Not»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «Absolute»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «Sqrt»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «Fma»))) [],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]]);
              (Pcon (SOME (Long «Ast» (Short «Shift»))) [Pvar «v3»],
               Con (SOME (Long «explorerProg» (Short «Let_3»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v6»);
                  Con (SOME (Long «explorerProg» (Short «Var_3»)))
                    [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (IntLit 0)]])]))) -/
def flat_to_clos_compile_smallnum_arith_v : v :=
  Closure (merge_env from_flatProg_env_21 (merge_env from_closProg_env_147 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v6"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallnum")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smalladd")))))
                            []]],
                  Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallnum")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smallsub")))))
                            []]],
                  Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallnum")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smallmult")))))
                            []]],
                  Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Div_1")))))
                [Pvar (implode (lit "v1"))],
              Mat (Ident («namespace».Short (implode (lit "v1"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Towardszero")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_to_clos_compile_trunc_div"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App (Test (Compare Leq) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                            If
                              (App (Test ast.Equal IntT)
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Lit (IntLit (int_of_num 3))])
                              (Lit (IntLit (int_of_num 1))) (Lit (IntLit (int_of_num 0)))],
                        Ident («namespace».Short (implode (lit "v6")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Rounddown")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_smallnum_div"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smalldiv")))))
                              []],
                        Ident («namespace».Short (implode (lit "v6")))])]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
                [Pvar (implode (lit "v2"))],
              Mat (Ident («namespace».Short (implode (lit "v2"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Towardszero")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_to_clos_compile_trunc_div"))),
                                    Ident («namespace».Short (implode (lit "v5")))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                            If
                              (App (Test ast.Equal IntT)
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Lit (IntLit (int_of_num 3))])
                              (Lit (IntLit (int_of_num 1))) (Lit (IntLit (int_of_num 0)))],
                        Ident («namespace».Short (implode (lit "v6")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Rounddown")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_smallnum_div"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallmod")))))
                              []],
                        Ident («namespace».Short (implode (lit "v6")))])]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xor"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Absolute"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sqrt"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fma"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Shift")))))
                [Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Ident («namespace».Short (implode (lit "v6"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Lit (IntLit (int_of_num 0))]])])))

/- HOL4: from_flatProg_env_22 =
  write «flat_to_clos_compile_smallnum_arith» flat_to_clos_compile_smallnum_arith_v from_flatProg_env_21 -/
def from_flatProg_env_22 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_smallnum_arith")) flat_to_clos_compile_smallnum_arith_v from_flatProg_env_21

/- HOL4: flat_to_clos_compile_smallnum_test_v =
  Closure (merge_env from_flatProg_env_22 (merge_env from_closProg_env_147 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Long «Ast» (Short «Equal_1»))) [],
               Con (SOME (Long «explorerProg» (Short «Op_2»)))
                 [Var (Short «v3»);
                  Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                       [Con (SOME (Long «explorerProg» (Short «Smallequal»))) []]]; Var (Short «v5»)]);
              (Pcon (SOME (Long «Ast» (Short «Compare»))) [Pvar «v1»],
               Mat (Var (Short «v1»))
                 [(Pcon (SOME (Long «Ast» (Short «Lt»))) [],
                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Var (Short «v3»);
                      Con (SOME (Long «explorerProg» (Short «Intop»)))
                        [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                           [Con (SOME (Long «explorerProg» (Short «Smallless»))) []]]; Var (Short «v5»)]);
                  (Pcon (SOME (Long «Ast» (Short «Gt»))) [],
                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Var (Short «v3»);
                      Con (SOME (Long «explorerProg» (Short «Intop»)))
                        [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                           [Con (SOME (Long «explorerProg» (Short «Smallgreater»))) []]]; Var (Short «v5»)]);
                  (Pcon (SOME (Long «Ast» (Short «Leq»))) [],
                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Var (Short «v3»);
                      Con (SOME (Long «explorerProg» (Short «Intop»)))
                        [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                           [Con (SOME (Long «explorerProg» (Short «Smalllesseq»))) []]]; Var (Short «v5»)]);
                  (Pcon (SOME (Long «Ast» (Short «Geq»))) [],
                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Var (Short «v3»);
                      Con (SOME (Long «explorerProg» (Short «Intop»)))
                        [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                           [Con (SOME (Long «explorerProg» (Short «Smallgreatereq»))) []]]; Var (Short «v5»)])]);
              (Pcon (SOME (Long «Ast» (Short «Altcompare»))) [Pvar «v2»],
               Con (SOME (Long «explorerProg» (Short «Op_2»)))
                 [Var (Short «v3»);
                  Con (SOME (Long «explorerProg» (Short «Intop»)))
                    [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                       [Con (SOME (Long «explorerProg» (Short «Smallequal»))) []]]; Var (Short «v5»)])]))) -/
def flat_to_clos_compile_smallnum_test_v : v :=
  Closure (merge_env from_flatProg_env_22 (merge_env from_closProg_env_147 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equal_1"))))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v3"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallnum")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smallequal")))))
                            []]],
                  Ident («namespace».Short (implode (lit "v5")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                [Pvar (implode (lit "v1"))],
              Mat (Ident («namespace».Short (implode (lit "v1"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Intop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallnum")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Smallless")))))
                                  []]],
                        Ident («namespace».Short (implode (lit "v5")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Gt"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Intop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallnum")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Smallgreater")))))
                                  []]],
                        Ident («namespace».Short (implode (lit "v5")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Leq"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Intop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallnum")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Smalllesseq")))))
                                  []]],
                        Ident («namespace».Short (implode (lit "v5")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Geq"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Intop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Smallnum")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Smallgreatereq")))))
                                  []]],
                        Ident («namespace».Short (implode (lit "v5")))])]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Altcompare")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v3"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Smallnum")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Smallequal")))))
                            []]],
                  Ident («namespace».Short (implode (lit "v5")))])])))

/- HOL4: from_flatProg_env_23 =
  write «flat_to_clos_compile_smallnum_test» flat_to_clos_compile_smallnum_test_v from_flatProg_env_22 -/
def from_flatProg_env_23 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_smallnum_test")) flat_to_clos_compile_smallnum_test_v from_flatProg_env_22

/- HOL4: NUM chr_tag backend_common_chr_tag_v ∧
  ∀refs po. ∃refs' po'.
    eval_rel (build_state refs po) (merge_env from_flatProg_env_23 (merge_env from_closProg_env_147 init_env))
      (Lit (IntLit 1)) (build_state (refs ++ refs') po') backend_common_chr_tag_v ∧
    (no_change_refs (Lit (IntLit 1)) ⇒ refs' = []) -/
/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_chr_tag_v : v := (HOL.Aux.specPick fun x => NUM chr_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_flatProg_env_23 (merge_env from_closProg_env_147 init_env))
          (Lit (IntLit (int_of_num 1))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 1))) → refs' = [])).val

/- HOL4: from_flatProg_env_24 = write «backend_common_chr_tag» backend_common_chr_tag_v from_flatProg_env_23 -/
def from_flatProg_env_24 : sem_env v :=
  write (implode (lit "backend_common_chr_tag")) backend_common_chr_tag_v from_flatProg_env_23

/- HOL4: flat_to_clos_compile_scan_v =
  Closure (merge_env from_flatProg_env_24 (merge_env from_closProg_env_147 init_env)) «v2»
    (Fun «v1»
       (Fun «v3»
          (Con (SOME (Long «explorerProg» (Short «Let_3»)))
             [Var (Short «v2»); Var (Short «v3»);
              Con (SOME (Long «explorerProg» (Short «If_4»)))
                [Var (Short «v2»);
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Memop»)))
                      [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                         [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 3)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)];
                          Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Long «explorerProg» (Short «If_4»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v2»);
                       Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                            [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 2)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)];
                             Con (SOME (Short «[]»)) []]]];
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v2»);
                       Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «Scanbyte»))) [Var (Short «v1»)]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 1)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 2)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Lit (IntLit 3)];
                                   Con (SOME (Short «[]»)) []]]]]];
                    Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                      [Var (Short «v2»);
                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v2»);
                          Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                               [App Opapp
                                  [Var (Short «backend_common_runtime_exn_tag»);
                                   Var (Short «backend_common_subscript_tag»)]]]; Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                   [Var (Short «v2»);
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v2»);
                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                            [App Opapp
                               [Var (Short «backend_common_runtime_exn_tag»);
                                Var (Short «backend_common_subscript_tag»)]]]; Con (SOME (Short «[]»)) []]]]]))) -/
def flat_to_clos_compile_scan_v : v :=
  Closure (merge_env from_flatProg_env_24 (merge_env from_closProg_env_147 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
          [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Ident («namespace».Short (implode (lit "v2"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Boundscheckbyte")))))
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Boundscheckbyte")))))
                              [App (Test (Compare Leq) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Scanbyte")))))
                              [Ident («namespace».Short (implode (lit "v1")))]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Blockop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Cons_1")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                        Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Cons_1")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                    Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: from_flatProg_env_25 = write «flat_to_clos_compile_scan» flat_to_clos_compile_scan_v from_flatProg_env_24 -/
def from_flatProg_env_25 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_scan")) flat_to_clos_compile_scan_v from_flatProg_env_24

/- HOL4: flat_to_clos_copybytestr_v =
  Closure (merge_env from_flatProg_env_25 (merge_env from_closProg_env_147 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «If_4»)))
       [Var (Short «v1»);
        Con (SOME (Long «explorerProg» (Short «Op_2»)))
          [Var (Short «v1»);
           Con (SOME (Long «explorerProg» (Short «Memop»)))
             [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
           Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 0)];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                 Con (SOME (Short «[]»)) []]]];
        Con (SOME (Long «explorerProg» (Short «If_4»)))
          [Var (Short «v1»);
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Memop»)))
                [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                   [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 1)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «explorerProg» (Short «If_4»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Memop»)))
                   [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                      [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v1»);
                       Con (SOME (Long «explorerProg» (Short «Intop»)))
                         [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                            [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 0)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 1)];
                                Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                       Con (SOME (Short «[]»)) []]]];
              Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Memop»)))
                   [Con (SOME (Long «explorerProg» (Short «Copybyte»)))
                      [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 0)];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 1)];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                          Con (SOME (Short «[]»)) []]]]];
              Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v1»);
                    Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                         [App Opapp
                            [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_subscript_tag»)]]];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «explorerProg» (Short «Raise_4»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                      [App Opapp
                         [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_subscript_tag»)]]];
                 Con (SOME (Short «[]»)) []]]];
        Con (SOME (Long «explorerProg» (Short «Raise_4»)))
          [Var (Short «v1»);
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                   [App Opapp [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_subscript_tag»)]]];
              Con (SOME (Short «[]»)) []]]]) -/
def flat_to_clos_copybytestr_v : v :=
  Closure (merge_env from_flatProg_env_25 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
      [Ident («namespace».Short (implode (lit "v1"))),
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
          [Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckbyte")))))
                  [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
          [Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Boundscheckbyte")))))
                      [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Boundscheckbyte")))))
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Intop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Smallnum")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Smalladd")))))
                                      []]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Copybyte")))))
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Cons_1")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                    Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Cons_1")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
          [Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                            Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                Con (some («namespace».Short (implode (lit "[]")))) []]]])

/- HOL4: from_flatProg_env_26 = write «flat_to_clos_copybytestr» flat_to_clos_copybytestr_v from_flatProg_env_25 -/
def from_flatProg_env_26 : sem_env v :=
  write (implode (lit "flat_to_clos_copybytestr")) flat_to_clos_copybytestr_v from_flatProg_env_25

/- HOL4: flat_to_clos_copybyteaw8_v =
  Closure (merge_env from_flatProg_env_26 (merge_env from_closProg_env_147 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «If_4»)))
       [Var (Short «v1»);
        Con (SOME (Long «explorerProg» (Short «Op_2»)))
          [Var (Short «v1»);
           Con (SOME (Long «explorerProg» (Short «Memop»)))
             [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
           Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 4)];
                 Con (SOME (Short «[]»)) []]]];
        Con (SOME (Long «explorerProg» (Short «If_4»)))
          [Var (Short «v1»);
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Memop»)))
                [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                   [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 3)];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 4)];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «explorerProg» (Short «If_4»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Memop»)))
                   [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                      [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v1»);
                       Con (SOME (Long «explorerProg» (Short «Intop»)))
                         [Con (SOME (Long «explorerProg» (Short «Smallnum»)))
                            [Con (SOME (Long «explorerProg» (Short «Smalladd»))) []]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 4)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 3)];
                                Con (SOME (Short «[]»)) []]]]];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 4)];
                       Con (SOME (Short «[]»)) []]]];
              Con (SOME (Long «explorerProg» (Short «If_4»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v1»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Less_2»))) []];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v1»);
                          Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                          Con (SOME (Short «[]»)) []];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 0)];
                          Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                   [Var (Short «v1»);
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v1»);
                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                         [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                            [App Opapp
                               [Var (Short «backend_common_runtime_exn_tag»);
                                Var (Short «backend_common_subscript_tag»)]]]; Con (SOME (Short «[]»)) []]];
                 Con (SOME (Long «explorerProg» (Short «If_4»)))
                   [Var (Short «v1»);
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v1»);
                       Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «Boundscheckbyte»)))
                            [App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                            [Var (Short «v1»);
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Add_2»))) []];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 0)];
                                   Con (SOME (Short «[]»)) []]]];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 1)];
                             Con (SOME (Short «[]»)) []]]];
                    Con (SOME (Long «explorerProg» (Short «Op_2»)))
                      [Var (Short «v1»);
                       Con (SOME (Long «explorerProg» (Short «Memop»)))
                         [Con (SOME (Long «explorerProg» (Short «Copybyte»)))
                            [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 0)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 1)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 2)];
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v1»); Lit (IntLit 3)];
                                   Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                        [Var (Short «v1»); Lit (IntLit 4)]; Con (SOME (Short «[]»)) []]]]]]];
                    Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                      [Var (Short «v1»);
                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v1»);
                          Con (SOME (Long «explorerProg» (Short «Blockop»)))
                            [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                               [App Opapp
                                  [Var (Short «backend_common_runtime_exn_tag»);
                                   Var (Short «backend_common_subscript_tag»)]]]; Con (SOME (Short «[]»)) []]]]];
              Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Op_2»)))
                   [Var (Short «v1»);
                    Con (SOME (Long «explorerProg» (Short «Blockop»)))
                      [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                         [App Opapp
                            [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_subscript_tag»)]]];
                    Con (SOME (Short «[]»)) []]]];
           Con (SOME (Long «explorerProg» (Short «Raise_4»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Op_2»)))
                [Var (Short «v1»);
                 Con (SOME (Long «explorerProg» (Short «Blockop»)))
                   [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                      [App Opapp
                         [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_subscript_tag»)]]];
                 Con (SOME (Short «[]»)) []]]];
        Con (SOME (Long «explorerProg» (Short «Raise_4»)))
          [Var (Short «v1»);
           Con (SOME (Long «explorerProg» (Short «Op_2»)))
             [Var (Short «v1»);
              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                   [App Opapp [Var (Short «backend_common_runtime_exn_tag»); Var (Short «backend_common_subscript_tag»)]]];
              Con (SOME (Short «[]»)) []]]]) -/
def flat_to_clos_copybyteaw8_v : v :=
  Closure (merge_env from_flatProg_env_26 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
      [Ident («namespace».Short (implode (lit "v1"))),
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
          [Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckbyte")))))
                  [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
          [Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Boundscheckbyte")))))
                      [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 3))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Boundscheckbyte")))))
                          [App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Intop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Smallnum")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Smalladd")))))
                                      []]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 3))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con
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
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Lit (IntLit (int_of_num 0))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Blockop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Cons_1")))))
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                        Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Memop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Boundscheckbyte")))))
                                  [App (Test (Compare Leq) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Con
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
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Op_2")))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Memop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Copybyte")))))
                                  [App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                Lit (IntLit (int_of_num 3))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                    Lit (IntLit (int_of_num 4))],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Raise_4")))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Blockop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Cons_1")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                            Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Cons_1")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                    Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Cons_1")))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
          [Ident («namespace».Short (implode (lit "v1"))),
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                            Ident («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                Con (some («namespace».Short (implode (lit "[]")))) []]]])

/- HOL4: from_flatProg_env_27 = write «flat_to_clos_copybyteaw8» flat_to_clos_copybyteaw8_v from_flatProg_env_26 -/
def from_flatProg_env_27 : sem_env v :=
  write (implode (lit "flat_to_clos_copybyteaw8")) flat_to_clos_copybyteaw8_v from_flatProg_env_26

/- HOL4: <pretty text omitted: 275529 term nodes> -/
def flat_to_clos_compile_op_v : v :=
  Closure (merge_env from_flatProg_env_27 (merge_env from_closProg_env_147 init_env)) (implode (lit "v40"))
    (Fun (implode (lit "v39"))
      (Fun (implode (lit "v41"))
        (Mat (Ident («namespace».Short (implode (lit "v39"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                [Pvar (implode (lit "v29"))],
              Mat (Ident («namespace».Short (implode (lit "v29"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_to_clos_compile_arith"))),
                                    Ident («namespace».Short (implode (lit "v40")))],
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindexarith")))))
                      [Pvar (implode (lit "v4"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_unsafe_index"))),
                                Ident («namespace».Short (implode (lit "v40")))],
                            Fun (implode (lit "v3"))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Short (implode (lit "flat_to_clos_compile_smallnum_arith"))),
                                          Ident («namespace».Short (implode (lit "v40")))],
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Ident («namespace».Short (implode (lit "v3")))])],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindextest")))))
                      [Pvar (implode (lit "v6"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_unsafe_index"))),
                                Ident («namespace».Short (implode (lit "v40")))],
                            Fun (implode (lit "v5"))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_to_clos_compile_smallnum_test"))),
                                          Ident («namespace».Short (implode (lit "v40")))],
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v5")))])],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
                      [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                    Mat (Ident («namespace».Short (implode (lit "v13"))))
                      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Ident («namespace».Short (implode (lit "v41"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))]]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                            [],
                          Mat (Ident («namespace».Short (implode (lit "v12"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Boolt")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v41"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Lit (IntLit (int_of_num 0))]]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v41"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Lit (IntLit (int_of_num 0))]]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Chart")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Ident («namespace».Short (implode (lit "v41"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "If_4")))))
                                      [Ident («namespace».Short (implode (lit "v40"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_2")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Con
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
                                                      («namespace».Short (implode (lit "Op_2")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Intop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Const_2")))))
                                                          [Lit (IntLit (int_of_num 0))]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_3")))))
                                                      [Ident («namespace».Short (implode (lit "v40"))),
                                                        Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Raise_4")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op_2")))))
                                              [Ident («namespace».Short (implode (lit "v40"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Blockop")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Cons_1")))))
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "backend_common_runtime_exn_tag"))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "backend_common_chr_tag")))]]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "If_4")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Op_2")))))
                                              [Ident («namespace».Short (implode (lit "v40"))),
                                                Con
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
                                                          («namespace».Short (implode (lit "Var_3")))))
                                                      [Ident («namespace».Short (implode (lit "v40"))),
                                                        Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Op_2")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Intop")))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Const_2")))))
                                                                  [Lit (IntLit (int_of_num 255))]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Raise_4")))))
                                              [Ident («namespace».Short (implode (lit "v40"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Op_2")))))
                                                  [Ident («namespace».Short (implode (lit "v40"))),
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Blockop")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Cons_1")))))
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "backend_common_runtime_exn_tag"))),
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "backend_common_chr_tag")))]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v40"))),
                                                Lit (IntLit (int_of_num 0))]]]]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v41"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Lit (IntLit (int_of_num 0))]]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Wordt")))))
                                  [Pvar (implode (lit "v7"))],
                                Mat (Ident («namespace».Short (implode (lit "v7"))))
                                  [(Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "W8")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "If_4")))))
                                            [Ident («namespace».Short (implode (lit "v40"))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_2")))))
                                                [Ident («namespace».Short (implode (lit "v40"))),
                                                  Con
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
                                                            («namespace».Short (implode (lit "Op_2")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Const_2")))))
                                                                [Lit (IntLit (int_of_num 0))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Ident («namespace».Short (implode (lit "v40"))),
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Op_2")))))
                                                [Ident («namespace».Short (implode (lit "v40"))),
                                                  Con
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
                                                            («namespace».Short (implode (lit "Op_2")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Intop")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Const_2")))))
                                                                [Lit (IntLit (int_of_num 256))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Var_3")))))
                                                            [Ident («namespace».Short (implode (lit "v40"))),
                                                              Lit (IntLit (int_of_num 0))],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "If_4")))))
                                                [Ident («namespace».Short (implode (lit "v40"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_2")))))
                                                    [Ident («namespace».Short (implode (lit "v40"))),
                                                      Con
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
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Intop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Const_2")))))
                                                                    [Lit (IntLit (int_of_num 256))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Ident («namespace».Short (implode (lit "v40"))),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_3")))))
                                                    [Ident («namespace».Short (implode (lit "v40"))),
                                                      Lit (IntLit (int_of_num 0))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Op_2")))))
                                                    [Ident («namespace».Short (implode (lit "v40"))),
                                                      Con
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
                                                                («namespace».Short (implode (lit "Op_2")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "None_1")))))
                                                                [],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Intop")))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "Const_2")))))
                                                                    [Lit (IntLit (int_of_num 256))]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Var_3")))))
                                                                [Ident («namespace».Short (implode (lit "v40"))),
                                                                  Lit (IntLit (int_of_num 0))],
                                                              Con (some («namespace».Short (implode (lit "[]"))))
                                                                []]]]]]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "W64")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Wordop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Wordfromint")))))
                                                []],
                                          Ident («namespace».Short (implode (lit "v41")))])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Float64t")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v41"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Lit (IntLit (int_of_num 0))]])]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Ident («namespace».Short (implode (lit "v41"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))]]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Ident («namespace».Short (implode (lit "v41"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))]]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                            [Pvar (implode (lit "v11"))],
                          Mat (Ident («namespace».Short (implode (lit "v11"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                                  [],
                                Mat (Ident («namespace».Short (implode (lit "v12"))))
                                  [(Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Boolt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intt")))))
                                        [],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "flat_to_clos_arg1"))),
                                              Ident («namespace».Short (implode (lit "v41")))],
                                          Fun (implode (lit "v8")) (Ident («namespace».Short (implode (lit "v8"))))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Chart")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Strt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Wordt")))))
                                        [Pvar (implode (lit "v9"))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Float64t")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                                  [],
                                Mat (Ident («namespace».Short (implode (lit "v12"))))
                                  [(Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Boolt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Intt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Wordop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Wordtoint")))))
                                                []],
                                          Ident («namespace».Short (implode (lit "v41")))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Chart")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Strt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Wordt")))))
                                        [Pvar (implode (lit "v10"))],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Float64t")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Let_3")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v41"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Var_3")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Lit (IntLit (int_of_num 0))]])])]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Ident («namespace».Short (implode (lit "v41"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Var_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Lit (IntLit (int_of_num 0))]])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Equal_2")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Polycompare")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Polycompare")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Ptrequal")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
                      [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                    Mat (Ident («namespace».Short (implode (lit "v21"))))
                      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Ident («namespace».Short (implode (lit "v40"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Blockop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Booltest")))))
                                    [Ident («namespace».Short (implode (lit "v22")))]],
                              Ident («namespace».Short (implode (lit "v41")))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt")))))
                            [],
                          Mat (Ident («namespace».Short (implode (lit "v22"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Equal_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Equal_2")))))
                                          []],
                                    Ident («namespace».Short (implode (lit "v41")))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Compare")))))
                                  [Pvar (implode (lit "v14"))],
                                Mat (Ident («namespace».Short (implode (lit "v14"))))
                                  [(Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Intop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Less_2")))))
                                                []],
                                          Ident («namespace».Short (implode (lit "v41")))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Gt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Intop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Greater_1")))))
                                                []],
                                          Ident («namespace».Short (implode (lit "v41")))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Leq")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Intop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Lesseq")))))
                                                []],
                                          Ident («namespace».Short (implode (lit "v41")))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Geq")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Intop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Greatereq")))))
                                                []],
                                          Ident («namespace».Short (implode (lit "v41")))])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Altcompare")))))
                                  [Pvar (implode (lit "v15"))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Equal_2")))))
                                          []],
                                    Ident («namespace».Short (implode (lit "v41")))])]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Ident («namespace».Short (implode (lit "v40"))),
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
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "W8")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v22")))]],
                              Ident («namespace».Short (implode (lit "v41")))]),
                        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt")))))
                            [],
                          Mat (Ident («namespace».Short (implode (lit "v22"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Equal_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Equal_2")))))
                                          []],
                                    Ident («namespace».Short (implode (lit "v41")))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Compare")))))
                                  [Pvar (implode (lit "v16"))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Memop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Stringcmp")))))
                                          [App (Test (Compare Lt) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v16")))]],
                                    Ident («namespace».Short (implode (lit "v41")))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Altcompare")))))
                                  [Pvar (implode (lit "v17"))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Memop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Stringcmp")))))
                                          [App (Test (Compare Leq) IntT)
                                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))],
                                            Ident («namespace».Short (implode (lit "v17")))]],
                                    Ident («namespace».Short (implode (lit "v41")))])]),
                        (Pcon
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                            [Pvar (implode (lit "v18"))],
                          Mat (Ident («namespace».Short (implode (lit "v18"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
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
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "W8")))))
                                              [],
                                            Ident («namespace».Short (implode (lit "v22")))]],
                                    Ident («namespace».Short (implode (lit "v41")))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Equal_2")))))
                                          []],
                                    Ident («namespace».Short (implode (lit "v41")))])]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t")))))
                            [],
                          Mat (Ident («namespace».Short (implode (lit "v22"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Equal_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Wordop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Fp_cmp")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Fp_equal")))))
                                              []]],
                                    Ident («namespace».Short (implode (lit "v41")))]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Compare")))))
                                  [Pvar (implode (lit "v19"))],
                                Mat (Ident («namespace».Short (implode (lit "v19"))))
                                  [(Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Lt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Wordop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Fp_cmp")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Fp_less")))))
                                                    []]],
                                          Ident («namespace».Short (implode (lit "v41")))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Gt")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Wordop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Fp_cmp")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Fp_greater")))))
                                                    []]],
                                          Ident («namespace».Short (implode (lit "v41")))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Leq")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Wordop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Fp_cmp")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Fp_lessequal")))))
                                                    []]],
                                          Ident («namespace».Short (implode (lit "v41")))]),
                                    (Pcon
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Geq")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Op_2")))))
                                        [Ident («namespace».Short (implode (lit "v40"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Wordop")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Fp_cmp")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Fp_greaterequal")))))
                                                    []]],
                                          Ident («namespace».Short (implode (lit "v41")))])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Altcompare")))))
                                  [Pvar (implode (lit "v20"))],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Wordop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Fp_cmp")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Fp_equal")))))
                                              []]],
                                    Ident («namespace».Short (implode (lit "v41")))])])]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_arg2"))),
                            Ident («namespace».Short (implode (lit "v41")))],
                        Fun (implode (lit "v24"))
                          (Fun (implode (lit "v23"))
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con (some («namespace».Short (implode (lit "None")))) [],
                                Ident («namespace».Short (implode (lit "v23"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v24"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign")))))
                      [],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_arg2"))),
                            Ident («namespace».Short (implode (lit "v41")))],
                        Fun (implode (lit "v26"))
                          (Fun (implode (lit "v25"))
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Update")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v26"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Op_2")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Intop")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Const_2")))))
                                                  [Lit (IntLit (int_of_num 0))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v25"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Ref")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 0))]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8alloc")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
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
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v40"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Refbyte")))))
                                      [App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckbyte")))))
                                      [App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Derefbyte")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8length")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Lengthbyte")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scaneq")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_scan"))),
                                Ident («namespace».Short (implode (lit "v40")))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scanneq")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_scan"))),
                                Ident («namespace».Short (implode (lit "v40")))],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckbyte")))))
                                      [App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Updatebyte")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v40"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckbit")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Derefbit")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon
                      (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckbit")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Updatebit")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v40"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystrstr")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_copybytestr"))),
                            Ident («namespace».Short (implode (lit "v40")))]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystraw8")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_copybyteaw8"))),
                            Ident («namespace».Short (implode (lit "v40")))]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8str")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_copybytestr"))),
                            Ident («namespace».Short (implode (lit "v40")))]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8aw8")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_to_clos_copybyteaw8"))),
                            Ident («namespace».Short (implode (lit "v40")))]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecvec")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_to_clos_copyword_checked"))),
                                    Ident («namespace».Short (implode (lit "v40")))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecarr")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_to_clos_copyword_checked"))),
                                    Ident («namespace».Short (implode (lit "v40")))],
                                App (Test (Compare Lt) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrvec")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_to_clos_copyword_checked"))),
                                    Ident («namespace».Short (implode (lit "v40")))],
                                App (Test (Compare Leq) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrarr")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_to_clos_copyword_checked"))),
                                    Ident («namespace».Short (implode (lit "v40")))],
                                App (Test (Compare Leq) IntT)
                                  [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xoraw8str_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Xorbyte")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fromlistbyte")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Explode")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tolistbyte")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckbyte")))))
                                      [App (Test (Compare Lt) IntT)
                                          [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Derefbytevec")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlen"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Lengthbytevec")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscaneq")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_scan"))),
                                Ident («namespace».Short (implode (lit "v40")))],
                            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscanneq")))))
                      [],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile_scan"))),
                                Ident («namespace».Short (implode (lit "v40")))],
                            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Concatbytevec")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vfromlist")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fromlist")))))
                              [Lit (IntLit (int_of_num 0))]],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Blockop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckblock")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "El_1")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vlength")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Lengthblock")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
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
                                          («namespace».Short (implode (lit "Op_2")))))
                                      [Ident («namespace».Short (implode (lit "v40"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Intop")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Const_2")))))
                                              [Lit (IntLit (int_of_num 0))]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Refarray")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]),
                  (Pcon
                      (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocempty")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 0))]]),
                  (Pcon
                      (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocfixed")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Ref")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckarray")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "El_1")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Alength")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Length")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "If_4")))))
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Boundscheckarray")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 1))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 2))],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Memop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Update")))))
                                      []],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Var_3")))))
                                      [Ident («namespace».Short (implode (lit "v40"))), Lit (IntLit (int_of_num 0))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Lit (IntLit (int_of_num 1))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Var_3")))))
                                              [Ident («namespace».Short (implode (lit "v40"))),
                                                Lit (IntLit (int_of_num 2))],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v40"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v40"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Blockop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Cons_1")))))
                                          [App Opapp
                                              [Ident
                                                  («namespace».Short (implode (lit "backend_common_runtime_exn_tag"))),
                                                Ident
                                                  («namespace».Short (implode (lit "backend_common_subscript_tag")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Derefbytevec")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "El_1")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "El_1")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Update")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Derefbyte")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Updatebyte")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Derefbit")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "Ast"))
                          («namespace».Short (implode (lit "Aw8updatebit_unsafe")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Updatebit")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Thunkop")))))
                      [Pvar (implode (lit "v27"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Thunkop")))))
                          [Ident («namespace».Short (implode (lit "v27")))],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Listappend")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Blockop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Listappend")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Configgc")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Configgc")))))
                              []],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ffi")))))
                      [Pvar (implode (lit "v28"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
                          [Ident («namespace».Short (implode (lit "v28")))],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Install")))))
                          [],
                        Ident («namespace».Short (implode (lit "v41")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Env_id"))))) [],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v41"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Lit (IntLit (int_of_num 0))]])]),
            (Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg"))
                    («namespace».Short (implode (lit "Globalvaralloc")))))
                [Pvar (implode (lit "v30"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Ident («namespace».Short (implode (lit "v40"))), Ident («namespace».Short (implode (lit "v41"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Globop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Allocglobal")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Ident («namespace».Short (implode (lit "v40"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Const_2")))))
                                    [Ident («namespace».Short (implode (lit "v30")))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]]),
            (Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globalvarinit")))))
                [Pvar (implode (lit "v31"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v40"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Setglobal")))))
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v31"))), Lit (IntLit (int_of_num 1))]]],
                  Ident («namespace».Short (implode (lit "v41")))]),
            (Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg"))
                    («namespace».Short (implode (lit "Globalvarlookup")))))
                [Pvar (implode (lit "v32"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v40"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Global")))))
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v32"))), Lit (IntLit (int_of_num 1))]]],
                  Ident («namespace».Short (implode (lit "v41")))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v40"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Tagleneq_1")))))
                        [Ident («namespace».Short (implode (lit "v34"))),
                          Ident («namespace».Short (implode (lit "v33")))]],
                  Ident («namespace».Short (implode (lit "v41")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq")))))
                [Pvar (implode (lit "v35"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v40"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Leneq_1")))))
                        [Ident («namespace».Short (implode (lit "v35")))]],
                  Ident («namespace».Short (implode (lit "v41")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El")))))
                [Pvar (implode (lit "v37"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_clos_arg1"))),
                      Ident («namespace».Short (implode (lit "v41")))],
                  Fun (implode (lit "v36"))
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                      [Ident («namespace».Short (implode (lit "v40"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Memop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "El_1")))))
                              []],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Const_2")))))
                                      [Ident («namespace».Short (implode (lit "v37")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Id"))))) [],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_clos_arg1"))),
                      Ident («namespace».Short (implode (lit "v41")))],
                  Fun (implode (lit "v38")) (Ident («namespace».Short (implode (lit "v38"))))])])))

/- HOL4: from_flatProg_env_28 = write «flat_to_clos_compile_op» flat_to_clos_compile_op_v from_flatProg_env_27 -/
def from_flatProg_env_28 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_op")) flat_to_clos_compile_op_v from_flatProg_env_27

/- HOL4: flat_to_clos_join_strings_v =
  Closure (merge_env from_flatProg_env_28 (merge_env from_closProg_env_147 init_env)) «v1»
    (Fun «v2»
       (If (App (Test Equal IntT) [App Strlen [Var (Short «v1»)]; Lit (IntLit 0)]) (Var (Short «v2»))
          (App Strcat
             [Con (SOME (Short «::»))
                [Var (Short «v1»);
                 Con (SOME (Short «::»))
                   [Lit (StrLit «_»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]]))) -/
def flat_to_clos_join_strings_v : v :=
  Closure (merge_env from_flatProg_env_28 (merge_env from_closProg_env_147 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (If
        (App (Test ast.Equal IntT)
          [App Strlen [Ident («namespace».Short (implode (lit "v1")))], Lit (IntLit (int_of_num 0))])
        (Ident («namespace».Short (implode (lit "v2"))))
        (App Strcat
          [Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Short (implode (lit "::"))))
                  [Lit (StrLit (implode (lit "_"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]])))

/- HOL4: from_flatProg_env_29 = write «flat_to_clos_join_strings» flat_to_clos_join_strings_v from_flatProg_env_28 -/
def from_flatProg_env_29 : sem_env v :=
  write (implode (lit "flat_to_clos_join_strings")) flat_to_clos_join_strings_v from_flatProg_env_28

/- HOL4: flat_to_clos_compile_v =
  Recclosure (merge_env from_flatProg_env_29 (merge_env from_closProg_env_147 init_env))
    [(«flat_to_clos_compile»,«v55»,
      Fun «v56»
        (Mat (Var (Short «v56»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v54»; Pvar «v53»],
             Mat (Var (Short «v53»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v54»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                          [Var (Short «v2»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                 Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                     Mat (App Opapp [Var (Short «flat_to_clos_dest_pat»); Var (Short «v6»)])
                       [(Pcon (SOME (Short «None»)) [],
                         App Opapp
                           [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                            Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                         Mat (Var (Short «v5»))
                           [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                  [Var (Short «v8»);
                                   App Opapp
                                     [Var (Long «List» (Short «hd»));
                                      App Opapp
                                        [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                         Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]];
                                   App Opapp
                                     [Var (Long «List» (Short «hd»));
                                      App Opapp
                                        [App Opapp
                                           [Var (Short «flat_to_clos_compile»);
                                            Con (SOME (Short «::»))
                                              [Con (SOME (Short «Some»)) [Var (Short «v4»)]; Var (Short «v55»)]];
                                         Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «[]»)) []])])]);
                    (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v10»; Pvar «v9»],
                     Con (SOME (Short «::»))
                       [App Opapp
                          [App Opapp [Var (Short «flat_to_clos_compile_lit»); Var (Short «v10»)]; Var (Short «v9»)];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
                     Let (SOME «v11»)
                       (Mat (Var (Short «v16»))
                          [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                           (Pcon (SOME (Short «Some»)) [Pvar «v14»],
                            Mat (Var (Short «v14»))
                              [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                App Opapp
                                  [App Opapp [Var (Short «flatlang_encode_ctor_tag»); Var (Short «v13»)];
                                   Var (Short «v12»)])])])
                       (Con (SOME (Short «::»))
                          [App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «flat_to_clos_smartcons»); Var (Short «v17»)]; Var (Short «v11»)];
                              App Opapp
                                [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v15»)]]];
                           Con (SOME (Short «[]»)) []]));
                    (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v19»; Pvar «v18»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                          [Var (Short «v19»);
                           App Opapp
                             [App Opapp
                                [Var (Short «indexedlists_findi»); Con (SOME (Short «Some»)) [Var (Short «v18»)]];
                              Var (Short «v55»)]]; Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Fn»)))
                          [Var (Short «v22»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) [];
                           Lit (IntLit 1);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp
                                   [Var (Short «flat_to_clos_compile»);
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Short «Some»)) [Var (Short «v21»)]; Var (Short «v55»)]];
                                 Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
                     Mat
                       (App Opapp
                          [App Opapp [Var (Short «flat_to_clos_dest_nop»); Var (Short «v25»)]; Var (Short «v24»)])
                       [(Pcon (SOME (Short «None»)) [],
                         Con (SOME (Short «::»))
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «flat_to_clos_compile_op»); Var (Short «v26»)];
                                  Var (Short «v25»)];
                               App Opapp
                                 [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                  App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v24»)]]];
                            Con (SOME (Short «[]»)) []]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                         App Opapp
                           [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                            Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]])]);
                    (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «If_4»)))
                          [Var (Short «v30»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                 Con (SOME (Short «::»)) [Var (Short «v29»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                 Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                 Con (SOME (Short «::»)) [Var (Short «v27»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v33»; Pvar «v32»; Pvar «v31»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                          [Var (Short «v33»);
                           Con (SOME (Long «explorerProg» (Short «Intop»)))
                             [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Lit (IntLit 0)]];
                           Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                          [Var (Short «v37»);
                           App Opapp
                             [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                              Con (SOME (Short «::»)) [Var (Short «v35»); Con (SOME (Short «[]»)) []]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp
                                   [Var (Short «flat_to_clos_compile»);
                                    Con (SOME (Short «::»)) [Var (Short «v36»); Var (Short «v55»)]];
                                 Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v48»; Pvar «v47»; Pvar «v46»],
                     Let (SOME «v44»)
                       (App ListAppend
                          [App Opapp
                             [App Opapp
                                [Var (Long «List» (Short «map»));
                                 Fun «v45»
                                   (Con (SOME (Short «Some»)) [App Opapp [Var (Short «fst»); Var (Short «v45»)]])];
                              Var (Short «v47»)]; Var (Short «v55»)])
                       (Con (SOME (Short «::»))
                          [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                             [App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «map»));
                                    Fun «v38»
                                      (App Opapp
                                         [App Opapp [Var (Short «flat_to_clos_join_strings»); Var (Short «v48»)];
                                          App Opapp [Var (Short «fst»); Var (Short «v38»)]])]; Var (Short «v47»)];
                              Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) [];
                              App Opapp
                                [App Opapp
                                   [Var (Long «List» (Short «map»));
                                    Fun «v43»
                                      (Mat (Var (Short «v43»))
                                         [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                                           Mat (Var (Short «v41»))
                                             [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                               Con NONE
                                                 [Lit (IntLit 1);
                                                  App Opapp
                                                    [Var (Long «List» (Short «hd»));
                                                     App Opapp
                                                       [App Opapp
                                                          [Var (Short «flat_to_clos_compile»);
                                                           Con (SOME (Short «::»))
                                                             [Con (SOME (Short «Some»)) [Var (Short «v40»)];
                                                              Var (Short «v44»)]];
                                                        Con (SOME (Short «::»))
                                                          [Var (Short «v39»); Con (SOME (Short «[]»)) []]]]])])])];
                                 Var (Short «v47»)];
                              App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v44»)];
                                    Con (SOME (Short «::»)) [Var (Short «v46»); Con (SOME (Short «[]»)) []]]]];
                           Con (SOME (Short «[]»)) []]));
                    (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v50»; Pvar «v49»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                          [Var (Short «v50»);
                           Con (SOME (Short «::»))
                             [App Opapp
                                [Var (Long «List» (Short «hd»));
                                 App Opapp
                                   [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                                    Con (SOME (Short «::»)) [Var (Short «v49»); Con (SOME (Short «[]»)) []]]];
                              Con (SOME (Short «[]»)) []];
                           Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                             [Var (Short «v50»);
                              Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v50»); Lit (IntLit 0)]]];
                        Con (SOME (Short «[]»)) []])]);
                (Pcon (SOME (Short «::»)) [Pvar «v52»; Pvar «v51»],
                 App ListAppend
                   [App Opapp
                      [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                       Con (SOME (Short «::»)) [Var (Short «v54»); Con (SOME (Short «[]»)) []]];
                    App Opapp
                      [App Opapp [Var (Short «flat_to_clos_compile»); Var (Short «v55»)];
                       Con (SOME (Short «::»)) [Var (Short «v52»); Var (Short «v51»)]]])])]))] «flat_to_clos_compile» -/
def flat_to_clos_compile_v : v :=
  Recclosure (merge_env from_flatProg_env_29 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "flat_to_clos_compile"), implode (lit "v55"),
        Fun (implode (lit "v56"))
          (Mat (Ident («namespace».Short (implode (lit "v56"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v54")), Pvar (implode (lit "v53"))],
                Mat (Ident («namespace».Short (implode (lit "v53"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v54"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_4")))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                            Mat
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_clos_dest_pat"))),
                                  Ident («namespace».Short (implode (lit "v6")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Handle_2")))))
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "flat_to_clos_compile"))),
                                                            Ident («namespace».Short (implode (lit "v55")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v7"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "flat_to_clos_compile"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Ident («namespace».Short (implode (lit "v4")))],
                                                                Ident («namespace».Short (implode (lit "v55")))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v3"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []])])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_to_clos_compile_lit"))),
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                            Let (some (implode (lit "v11")))
                              (Mat (Ident («namespace».Short (implode (lit "v16"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Lit (IntLit (int_of_num 0))),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v14"))],
                                    Mat (Ident («namespace».Short (implode (lit "v14"))))
                                      [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "flatlang_encode_ctor_tag"))),
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              Ident («namespace».Short (implode (lit "v12")))])])])
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "flat_to_clos_smartcons"))),
                                              Ident («namespace».Short (implode (lit "v17")))],
                                          Ident («namespace».Short (implode (lit "v11")))],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                              Ident («namespace».Short (implode (lit "v55")))],
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "rev")))),
                                              Ident («namespace».Short (implode (lit "v15")))]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_local")))))
                              [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v19"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "indexedlists_findi"))),
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Ident («namespace».Short (implode (lit "v18")))]],
                                        Ident («namespace».Short (implode (lit "v55")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Fn")))))
                                  [Ident («namespace».Short (implode (lit "v22"))),
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    Lit (IntLit (int_of_num 1)),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con (some («namespace».Short (implode (lit "Some"))))
                                                      [Ident («namespace».Short (implode (lit "v21")))],
                                                    Ident («namespace».Short (implode (lit "v55")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v20"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "flat_to_clos_dest_nop"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v24")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "flat_to_clos_compile_op"))),
                                                  Ident («namespace».Short (implode (lit "v26")))],
                                              Ident («namespace».Short (implode (lit "v25")))],
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                  Ident («namespace».Short (implode (lit "v55")))],
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "rev")))),
                                                  Ident («namespace».Short (implode (lit "v24")))]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v23"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                                Pvar (implode (lit "v27"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Ident («namespace».Short (implode (lit "v30"))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v29"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v28"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                Ident («namespace».Short (implode (lit "v55")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v27"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v33"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Intop")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Const_2")))))
                                          [Lit (IntLit (int_of_num 0))]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35")),
                                Pvar (implode (lit "v34"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Ident («namespace».Short (implode (lit "v37"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                            Ident («namespace».Short (implode (lit "v55")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v35"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v36"))),
                                                    Ident («namespace».Short (implode (lit "v55")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v34"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                            Let (some (implode (lit "v44")))
                              (App ListAppend
                                [App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "map")))),
                                          Fun (implode (lit "v45"))
                                            (Con (some («namespace».Short (implode (lit "Some"))))
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "fst"))),
                                                    Ident («namespace».Short (implode (lit "v45")))]])],
                                      Ident («namespace».Short (implode (lit "v47")))],
                                  Ident («namespace».Short (implode (lit "v55")))])
                              (Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Letrec_1")))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v38"))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_to_clos_join_strings"))),
                                                        Ident («namespace».Short (implode (lit "v48")))],
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "fst"))),
                                                        Ident («namespace».Short (implode (lit "v38")))]])],
                                          Ident («namespace».Short (implode (lit "v47")))],
                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v43"))
                                                (Mat (Ident («namespace».Short (implode (lit "v43"))))
                                                  [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v41"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                                            Con none
                                                              [Lit (IntLit (int_of_num 1)),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "hd")))),
                                                                    App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "flat_to_clos_compile"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "::"))))
                                                                              [Con
                                                                                  (some
                                                                                    («namespace».Short
                                                                                      (implode (lit "Some"))))
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v40")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v44")))]],
                                                                        Con
                                                                          (some
                                                                            («namespace».Short (implode (lit "::"))))
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v39"))),
                                                                            Con
                                                                              (some
                                                                                («namespace».Short
                                                                                  (implode (lit "[]"))))
                                                                              []]]]])])])],
                                          Ident («namespace».Short (implode (lit "v47")))],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "List"))
                                              («namespace».Short (implode (lit "hd")))),
                                          App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                  Ident («namespace».Short (implode (lit "v44")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v46"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick")))))
                              [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Ident («namespace».Short (implode (lit "v50"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "hd")))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                                    Ident («namespace».Short (implode (lit "v55")))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v49"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Tick_4")))))
                                      [Ident («namespace».Short (implode (lit "v50"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Var_3")))))
                                          [Ident («namespace».Short (implode (lit "v50"))),
                                            Lit (IntLit (int_of_num 0))]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                      App ListAppend
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                  Ident («namespace».Short (implode (lit "v55")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v54"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                                  Ident («namespace».Short (implode (lit "v55")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v52"))),
                                  Ident («namespace».Short (implode (lit "v51")))]]])])]))]
    (implode (lit "flat_to_clos_compile"))

/- HOL4: from_flatProg_env_30 = write «flat_to_clos_compile» flat_to_clos_compile_v from_flatProg_env_29 -/
def from_flatProg_env_30 : sem_env v :=
  write (implode (lit "flat_to_clos_compile")) flat_to_clos_compile_v from_flatProg_env_29

/- HOL4: flat_to_clos_compile_decs_v =
  Recclosure (merge_env from_flatProg_env_30 (merge_env from_closProg_env_147 init_env))
    [(«flat_to_clos_compile_decs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp
               [App Opapp [Var (Short «flat_to_clos_compile»); Con (SOME (Short «[]»)) []];
                Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]];
             App Opapp [Var (Short «flat_to_clos_compile_decs»); Var (Short «v1»)]])])] «flat_to_clos_compile_decs» -/
def flat_to_clos_compile_decs_v : v :=
  Recclosure (merge_env from_flatProg_env_30 (merge_env from_closProg_env_147 init_env))
    [(implode (lit "flat_to_clos_compile_decs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_to_clos_compile"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_to_clos_compile_decs"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "flat_to_clos_compile_decs"))

/- HOL4: from_flatProg_env_31 = write «flat_to_clos_compile_decs» flat_to_clos_compile_decs_v from_flatProg_env_30 -/
def from_flatProg_env_31 : sem_env v :=
  write (implode (lit "flat_to_clos_compile_decs")) flat_to_clos_compile_decs_v from_flatProg_env_30

end from_flatProg
