import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.ClosAnnotate
import CakeML.Compiler.Backend.ClosCall
import CakeML.Compiler.Backend.ClosKnown
import CakeML.Compiler.Backend.ClosLang
import CakeML.Compiler.Backend.ClosToBvl
import CakeML.Compiler.Backend.DbVars
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.FromBvlProg
import CakeML.Compiler.Bootstrap.Translation.FromClosProg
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
import CakeML.Compiler.Bootstrap.Translation.Generated.FromBvlProg3
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_closProg
open HOL
open ast (Andalso Arith BoolT CharT Compare Con Equality Explode FromTo Fun Ident IntLit IntT Leq ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar RoundDown StrLit StrT Strlen Test W64 WordT arith div_round lop opb pat prim_type test word_size)
open backend_common (closure_tag empty_metadata metadata partial_app_tag tra tuple_tag)
open closLang (Call Fn Handle Letrec Op Raise Tick pure)
open clos_annotate (alt_free no_overlap)
open clos_call (free)
open clos_known (gO_Int gO_None gO_NullTuple globalOpt inlD_Annotate inlD_LetInline inlD_Nothing inliningDecision)
open clos_to_bvl (force_thunk_code num_added_globals partial_app_label_table_loc)
open db_vars (db_var_set)
open explorerProg (BACKEND_COMMON_METADATA_TYPE BVL_EXP_TYPE CLOSLANG_EXP_TYPE)
open from_bvlProg (from_bvlProg_env_167)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (INT NUM build_state no_change_refs)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)

/- HOL4: clos_mti_collect_apps_v =
  Recclosure (merge_env empty_env (merge_env from_bvlProg_env_167 init_env))
    [(«clos_mti_collect_apps»,«v39»,
      Fun «v40»
        (Fun «v41»
           (Mat (Var (Short «v41»))
              [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «If_4»)))
                     [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Let_3»)))
                     [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Raise_4»))) [Var (Short «v11»); Var (Short «v10»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                     [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Tick_4»))) [Var (Short «v16»); Var (Short «v15»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Call_4»)))
                     [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
                Mat (Var (Short «v24»))
                  [(Pcon (SOME (Short «None»)) [],
                    If
                      (App (Test (Compare Leq) IntT)
                         [App (Arith Add IntT)
                            [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v40»)];
                             App Opapp [Var (Long «List» (Short «length»)); Var (Short «v22»)]]; Var (Short «v39»)])
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «clos_mti_collect_apps»); Var (Short «v39»)];
                             App ListAppend [Var (Short «v40»); Var (Short «v22»)]]; Var (Short «v23»)])
                      (Con NONE
                         [Var (Short «v40»);
                          Con (SOME (Long «explorerProg» (Short «App_1»)))
                            [Var (Short «v25»); Con (SOME (Short «None»)) []; Var (Short «v23»); Var (Short «v22»)]]));
                   (Pcon (SOME (Short «Some»)) [Pvar «v21»],
                    Con NONE
                      [Var (Short «v40»);
                       Con (SOME (Long «explorerProg» (Short «App_1»)))
                         [Var (Short «v25»); Con (SOME (Short «Some»)) [Var (Short «v21»)]; Var (Short «v23»);
                          Var (Short «v22»)]])]);
               (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                  [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Fn»)))
                     [Var (Short «v30»); Var (Short «v29»); Var (Short «v28»); Var (Short «v27»); Var (Short «v26»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                  [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                     [Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»); Var (Short «v31»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
                Con NONE
                  [Var (Short «v40»);
                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Var (Short «v38»); Var (Short «v37»); Var (Short «v36»)]])])))] «clos_mti_collect_apps» -/
def clos_mti_collect_apps_v : v :=
  Recclosure (merge_env empty_env (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_mti_collect_apps"), implode (lit "v39"),
        Fun (implode (lit "v40"))
          (Fun (implode (lit "v41"))
            (Mat (Ident («namespace».Short (implode (lit "v41"))))
              [(Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                      Pvar (implode (lit "v3"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                        [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4"))),
                          Ident («namespace».Short (implode (lit "v3")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                          Ident («namespace».Short (implode (lit "v7")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Raise_4")))))
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Handle_2")))))
                        [Ident («namespace».Short (implode (lit "v14"))),
                          Ident («namespace».Short (implode (lit "v13"))),
                          Ident («namespace».Short (implode (lit "v12")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Tick_4")))))
                        [Ident («namespace».Short (implode (lit "v16"))),
                          Ident («namespace».Short (implode (lit "v15")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                      Pvar (implode (lit "v17"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_4")))))
                        [Ident («namespace».Short (implode (lit "v20"))),
                          Ident («namespace».Short (implode (lit "v19"))),
                          Ident («namespace».Short (implode (lit "v18"))),
                          Ident («namespace».Short (implode (lit "v17")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                    [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23")),
                      Pvar (implode (lit "v22"))],
                  Mat (Ident («namespace».Short (implode (lit "v24"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        ast.If
                          (ast.App (Test (Compare Leq) IntT)
                            [ast.App (Arith ast.Add IntT)
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v40")))],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v22")))]],
                              Ident («namespace».Short (implode (lit "v39")))])
                          (ast.App Opapp
                            [ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_mti_collect_apps"))),
                                      Ident («namespace».Short (implode (lit "v39")))],
                                  ast.App ListAppend
                                    [Ident («namespace».Short (implode (lit "v40"))),
                                      Ident («namespace».Short (implode (lit "v22")))]],
                              Ident («namespace».Short (implode (lit "v23")))])
                          (Con none
                            [Ident («namespace».Short (implode (lit "v40"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App_1")))))
                                [Ident («namespace».Short (implode (lit "v25"))),
                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                  Ident («namespace».Short (implode (lit "v23"))),
                                  Ident («namespace».Short (implode (lit "v22")))]])),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v21"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Ident («namespace».Short (implode (lit "v25"))),
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v21")))],
                                Ident («namespace».Short (implode (lit "v23"))),
                                Ident («namespace».Short (implode (lit "v22")))]])]),
                (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                      Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                        [Ident («namespace».Short (implode (lit "v30"))),
                          Ident («namespace».Short (implode (lit "v29"))),
                          Ident («namespace».Short (implode (lit "v28"))),
                          Ident («namespace».Short (implode (lit "v27"))),
                          Ident («namespace».Short (implode (lit "v26")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                    [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                      Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec_1")))))
                        [Ident («namespace».Short (implode (lit "v35"))),
                          Ident («namespace».Short (implode (lit "v34"))),
                          Ident («namespace».Short (implode (lit "v33"))),
                          Ident («namespace».Short (implode (lit "v32"))),
                          Ident («namespace».Short (implode (lit "v31")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v40"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v38"))),
                          Ident («namespace».Short (implode (lit "v37"))),
                          Ident («namespace».Short (implode (lit "v36")))]])])))]
    (implode (lit "clos_mti_collect_apps"))

/- HOL4: from_closProg_env = write «clos_mti_collect_apps» clos_mti_collect_apps_v empty_env -/
def from_closProg_env : sem_env v :=
  write (implode (lit "clos_mti_collect_apps")) clos_mti_collect_apps_v empty_env

/- HOL4: clos_mti_collect_args_v =
  Recclosure (merge_env from_closProg_env (merge_env from_bvlProg_env_167 init_env))
    [(«clos_mti_collect_args»,«v40»,
      Fun «v41»
        (Fun «v42»
           (Mat (Var (Short «v42»))
              [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «If_4»)))
                     [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Let_3»)))
                     [Var (Short «v9»); Var (Short «v8»); Var (Short «v7»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Raise_4»))) [Var (Short «v11»); Var (Short «v10»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                     [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Tick_4»))) [Var (Short «v16»); Var (Short «v15»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Call_4»)))
                     [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»); Var (Short «v17»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «App_1»)))
                     [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»); Var (Short «v21»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                  [Pvar «v31»; Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                Mat (Var (Short «v30»))
                  [(Pcon (SOME (Short «None»)) [],
                    Mat (Var (Short «v29»))
                      [(Pcon (SOME (Short «None»)) [],
                        If
                          (App (Test (Compare Leq) IntT)
                             [App (Arith Add IntT) [Var (Short «v41»); Var (Short «v28»)]; Var (Short «v40»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Short «clos_mti_collect_args»); Var (Short «v40»)];
                                 App (Arith Add IntT) [Var (Short «v41»); Var (Short «v28»)]]; Var (Short «v27»)])
                          (Con NONE
                             [Var (Short «v41»);
                              Con (SOME (Long «explorerProg» (Short «Fn»)))
                                [Var (Short «v31»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) [];
                                 Var (Short «v28»); Var (Short «v27»)]]));
                       (Pcon (SOME (Short «Some»)) [Pvar «v25»],
                        Con NONE
                          [Var (Short «v41»);
                           Con (SOME (Long «explorerProg» (Short «Fn»)))
                             [Var (Short «v31»); Con (SOME (Short «None»)) [];
                              Con (SOME (Short «Some»)) [Var (Short «v25»)]; Var (Short «v28»); Var (Short «v27»)]])]);
                   (Pcon (SOME (Short «Some»)) [Pvar «v26»],
                    Con NONE
                      [Var (Short «v41»);
                       Con (SOME (Long «explorerProg» (Short «Fn»)))
                         [Var (Short «v31»); Con (SOME (Short «Some»)) [Var (Short «v26»)]; Var (Short «v29»);
                          Var (Short «v28»); Var (Short «v27»)]])]);
               (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                  [Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                     [Var (Short «v36»); Var (Short «v35»); Var (Short «v34»); Var (Short «v33»); Var (Short «v32»)]]);
               (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
                Con NONE
                  [Var (Short «v41»);
                   Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Var (Short «v39»); Var (Short «v38»); Var (Short «v37»)]])])))] «clos_mti_collect_args» -/
def clos_mti_collect_args_v : v :=
  Recclosure (merge_env from_closProg_env (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_mti_collect_args"), implode (lit "v40"),
        Fun (implode (lit "v41"))
          (Fun (implode (lit "v42"))
            (Mat (Ident («namespace».Short (implode (lit "v42"))))
              [(Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                      Pvar (implode (lit "v3"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                        [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4"))),
                          Ident («namespace».Short (implode (lit "v3")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                        [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                          Ident («namespace».Short (implode (lit "v7")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Raise_4")))))
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Handle_2")))))
                        [Ident («namespace».Short (implode (lit "v14"))),
                          Ident («namespace».Short (implode (lit "v13"))),
                          Ident («namespace».Short (implode (lit "v12")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Tick_4")))))
                        [Ident («namespace».Short (implode (lit "v16"))),
                          Ident («namespace».Short (implode (lit "v15")))]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                      Pvar (implode (lit "v17"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Call_4")))))
                        [Ident («namespace».Short (implode (lit "v20"))),
                          Ident («namespace».Short (implode (lit "v19"))),
                          Ident («namespace».Short (implode (lit "v18"))),
                          Ident («namespace».Short (implode (lit "v17")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                    [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                      Pvar (implode (lit "v21"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                        [Ident («namespace».Short (implode (lit "v24"))),
                          Ident («namespace».Short (implode (lit "v23"))),
                          Ident («namespace».Short (implode (lit "v22"))),
                          Ident («namespace».Short (implode (lit "v21")))]]),
                (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29")),
                      Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                  Mat (Ident («namespace».Short (implode (lit "v30"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              ast.If
                                (ast.App (Test (Compare Leq) IntT)
                                  [ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v41"))),
                                        Ident («namespace».Short (implode (lit "v28")))],
                                    Ident («namespace».Short (implode (lit "v40")))])
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_mti_collect_args"))),
                                            Ident («namespace».Short (implode (lit "v40")))],
                                        ast.App (Arith ast.Add IntT)
                                          [Ident («namespace».Short (implode (lit "v41"))),
                                            Ident («namespace».Short (implode (lit "v28")))]],
                                    Ident («namespace».Short (implode (lit "v27")))])
                                (Con none
                                  [Ident («namespace».Short (implode (lit "v41"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Fn")))))
                                      [Ident («namespace».Short (implode (lit "v31"))),
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Ident («namespace».Short (implode (lit "v28"))),
                                        Ident («namespace».Short (implode (lit "v27")))]])),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v25"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v41"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Fn")))))
                                    [Ident («namespace».Short (implode (lit "v31"))),
                                      Con (some («namespace».Short (implode (lit "None")))) [],
                                      Con (some («namespace».Short (implode (lit "Some"))))
                                        [Ident («namespace».Short (implode (lit "v25")))],
                                      Ident («namespace».Short (implode (lit "v28"))),
                                      Ident («namespace».Short (implode (lit "v27")))]])]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v26"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v41"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fn")))))
                              [Ident («namespace».Short (implode (lit "v31"))),
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v26")))],
                                Ident («namespace».Short (implode (lit "v29"))),
                                Ident («namespace».Short (implode (lit "v28"))),
                                Ident («namespace».Short (implode (lit "v27")))]])]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                    [Pvar (implode (lit "v36")), Pvar (implode (lit "v35")), Pvar (implode (lit "v34")),
                      Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec_1")))))
                        [Ident («namespace».Short (implode (lit "v36"))),
                          Ident («namespace».Short (implode (lit "v35"))),
                          Ident («namespace».Short (implode (lit "v34"))),
                          Ident («namespace».Short (implode (lit "v33"))),
                          Ident («namespace».Short (implode (lit "v32")))]]),
                (Pcon
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v41"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Ident («namespace».Short (implode (lit "v39"))),
                          Ident («namespace».Short (implode (lit "v38"))),
                          Ident («namespace».Short (implode (lit "v37")))]])])))]
    (implode (lit "clos_mti_collect_args"))

/- HOL4: from_closProg_env_0 = write «clos_mti_collect_args» clos_mti_collect_args_v from_closProg_env -/
def from_closProg_env_0 : sem_env v :=
  write (implode (lit "clos_mti_collect_args")) clos_mti_collect_args_v from_closProg_env

/- HOL4: clos_mti_intro_multi_v =
  Recclosure (merge_env from_closProg_env_0 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_mti_intro_multi»,«v59»,
      Fun «v60»
        (Mat (Var (Short «v60»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v58»; Pvar «v57»],
             Mat (Var (Short «v57»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v58»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «If_4»)))
                          [Var (Short «v6»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                          [Var (Short «v9»);
                           App Opapp
                             [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)]; Var (Short «v8»)];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                          [Var (Short «v11»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                          [Var (Short «v14»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]];
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                          [Var (Short «v16»);
                           App Opapp
                             [Var (Long «List» (Short «hd»));
                              App Opapp
                                [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                 Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]]]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                          [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»);
                           App Opapp
                             [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)]; Var (Short «v17»)]];
                        Con (SOME (Short «[]»)) []]);
                    (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                     Mat (Var (Short «v27»))
                       [(Pcon (SOME (Short «None»)) [],
                         Let (SOME «v23»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «clos_mti_collect_apps»); Var (Short «v59»)]; Var (Short «v25»)];
                               Var (Short «v26»)])
                           (Mat (Var (Short «v23»))
                              [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                                Con (SOME (Short «::»))
                                  [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                     [Var (Short «v28»); Con (SOME (Short «None»)) [];
                                      App Opapp
                                        [Var (Long «List» (Short «hd»));
                                         App Opapp
                                           [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                            Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]]];
                                      App Opapp
                                        [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                         Var (Short «v22»)]]; Con (SOME (Short «[]»)) []])]));
                        (Pcon (SOME (Short «Some»)) [Pvar «v24»],
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «App_1»)))
                              [Var (Short «v28»); Con (SOME (Short «Some»)) [Var (Short «v24»)];
                               App Opapp
                                 [Var (Long «List» (Short «hd»));
                                  App Opapp
                                    [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                     Con (SOME (Short «::»)) [Var (Short «v26»); Con (SOME (Short «[]»)) []]]];
                               App Opapp
                                 [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)]; Var (Short «v25»)]];
                            Con (SOME (Short «[]»)) []])]);
                    (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                       [Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»],
                     Mat (Var (Short «v37»))
                       [(Pcon (SOME (Short «None»)) [],
                         Mat (Var (Short «v36»))
                           [(Pcon (SOME (Short «None»)) [],
                             Let (SOME «v31»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «clos_mti_collect_args»); Var (Short «v59»)];
                                      Var (Short «v35»)]; Var (Short «v34»)])
                               (Mat (Var (Short «v31»))
                                  [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                         [Var (Short «v38»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) [];
                                          Var (Short «v30»);
                                          App Opapp
                                            [Var (Long «List» (Short «hd»));
                                             App Opapp
                                               [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                                Con (SOME (Short «::»)) [Var (Short «v29»); Con (SOME (Short «[]»)) []]]]];
                                       Con (SOME (Short «[]»)) []])]));
                            (Pcon (SOME (Short «Some»)) [Pvar «v32»],
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                  [Var (Short «v38»); Con (SOME (Short «None»)) [];
                                   Con (SOME (Short «Some»)) [Var (Short «v32»)]; Var (Short «v35»);
                                   App Opapp
                                     [Var (Long «List» (Short «hd»));
                                      App Opapp
                                        [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                         Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «[]»)) []])]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v33»],
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Fn»)))
                              [Var (Short «v38»); Con (SOME (Short «Some»)) [Var (Short «v33»)]; Var (Short «v36»);
                               Var (Short «v35»);
                               App Opapp
                                 [Var (Long «List» (Short «hd»));
                                  App Opapp
                                    [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                     Con (SOME (Short «::»)) [Var (Short «v34»); Con (SOME (Short «[]»)) []]]]];
                            Con (SOME (Short «[]»)) []])]);
                    (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                       [Pvar «v51»; Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
                     Mat (Var (Short «v50»))
                       [(Pcon (SOME (Short «None»)) [],
                         Mat (Var (Short «v49»))
                           [(Pcon (SOME (Short «None»)) [],
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                  [Var (Short «v51»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) [];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «List» (Short «map»));
                                         Fun «v44»
                                           (Mat (Var (Short «v44»))
                                              [(Pcon NONE [Pvar «v43»; Pvar «v42»],
                                                Let (SOME «v41»)
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Short «clos_mti_collect_args»); Var (Short «v59»)];
                                                         Var (Short «v43»)]; Var (Short «v42»)])
                                                  (Mat (Var (Short «v41»))
                                                     [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                                                       Con NONE
                                                         [Var (Short «v40»);
                                                          App Opapp
                                                            [Var (Long «List» (Short «hd»));
                                                             App Opapp
                                                               [App Opapp
                                                                  [Var (Short «clos_mti_intro_multi»);
                                                                   Var (Short «v59»)];
                                                                Con (SOME (Short «::»))
                                                                  [Var (Short «v39»); Con (SOME (Short «[]»)) []]]]])]))])];
                                      Var (Short «v48»)];
                                   App Opapp
                                     [Var (Long «List» (Short «hd»));
                                      App Opapp
                                        [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                         Con (SOME (Short «::»)) [Var (Short «v47»); Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «[]»)) []]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v45»],
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                  [Var (Short «v51»); Con (SOME (Short «None»)) [];
                                   Con (SOME (Short «Some»)) [Var (Short «v45»)]; Var (Short «v48»);
                                   App Opapp
                                     [Var (Long «List» (Short «hd»));
                                      App Opapp
                                        [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                         Con (SOME (Short «::»)) [Var (Short «v47»); Con (SOME (Short «[]»)) []]]]];
                                Con (SOME (Short «[]»)) []])]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v46»],
                         Con (SOME (Short «::»))
                           [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                              [Var (Short «v51»); Con (SOME (Short «Some»)) [Var (Short «v46»)]; Var (Short «v49»);
                               Var (Short «v48»);
                               App Opapp
                                 [Var (Long «List» (Short «hd»));
                                  App Opapp
                                    [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                                     Con (SOME (Short «::»)) [Var (Short «v47»); Con (SOME (Short «[]»)) []]]]];
                            Con (SOME (Short «[]»)) []])]);
                    (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v54»; Pvar «v53»; Pvar «v52»],
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                          [Var (Short «v54»); Var (Short «v53»);
                           App Opapp
                             [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)]; Var (Short «v52»)]];
                        Con (SOME (Short «[]»)) []])]);
                (Pcon (SOME (Short «::»)) [Pvar «v56»; Pvar «v55»],
                 Con (SOME (Short «::»))
                   [App Opapp
                      [Var (Long «List» (Short «hd»));
                       App Opapp
                         [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                          Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]]];
                    Con (SOME (Short «::»))
                      [App Opapp
                         [Var (Long «List» (Short «hd»));
                          App Opapp
                            [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)];
                             Con (SOME (Short «::»)) [Var (Short «v56»); Con (SOME (Short «[]»)) []]]];
                       App Opapp [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v59»)]; Var (Short «v55»)]]])])]))]
    «clos_mti_intro_multi» -/
def clos_mti_intro_multi_v : v :=
  Recclosure (merge_env from_closProg_env_0 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_mti_intro_multi"), implode (lit "v59"),
        Fun (implode (lit "v60"))
          (Mat (Ident («namespace».Short (implode (lit "v60"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v58")), Pvar (implode (lit "v57"))],
                Mat (Ident («namespace».Short (implode (lit "v57"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v58"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Var_3")))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_4")))))
                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                                Pvar (implode (lit "v3"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "If_4")))))
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v4"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v3"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_3")))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Let_3")))))
                                  [Ident («namespace».Short (implode (lit "v9"))),
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                            Ident («namespace».Short (implode (lit "v59")))],
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Raise_4")))))
                                  [Ident («namespace».Short (implode (lit "v11"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v10"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_2")))))
                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Handle_2")))))
                                  [Ident («namespace».Short (implode (lit "v14"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v12"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_4")))))
                              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Tick_4")))))
                                  [Ident («namespace».Short (implode (lit "v16"))),
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "hd")))),
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_4")))))
                              [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                                Pvar (implode (lit "v17"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Call_4")))))
                                  [Ident («namespace».Short (implode (lit "v20"))),
                                    Ident («namespace».Short (implode (lit "v19"))),
                                    Ident («namespace».Short (implode (lit "v18"))),
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                            Ident («namespace».Short (implode (lit "v59")))],
                                        Ident («namespace».Short (implode (lit "v17")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
                                Pvar (implode (lit "v25"))],
                            Mat (Ident («namespace».Short (implode (lit "v27"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  ast.Let (some (implode (lit "v23")))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_mti_collect_apps"))),
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Ident («namespace».Short (implode (lit "v25")))],
                                        Ident («namespace».Short (implode (lit "v26")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v23"))))
                                      [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App_1")))))
                                                [Ident («namespace».Short (implode (lit "v28"))),
                                                  Con (some («namespace».Short (implode (lit "None")))) [],
                                                  ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "hd")))),
                                                      ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "clos_mti_intro_multi"))),
                                                              Ident («namespace».Short (implode (lit "v59")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [Ident («namespace».Short (implode (lit "v21"))),
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                                  ast.App Opapp
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                          Ident («namespace».Short (implode (lit "v59")))],
                                                      Ident («namespace».Short (implode (lit "v22")))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []])])),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v24"))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "App_1")))))
                                        [Ident («namespace».Short (implode (lit "v28"))),
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v24")))],
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v26"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                  Ident («namespace».Short (implode (lit "v59")))],
                                              Ident («namespace».Short (implode (lit "v25")))]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fn")))))
                              [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
                                Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                            Mat (Ident («namespace».Short (implode (lit "v37"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Mat (Ident («namespace».Short (implode (lit "v36"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        ast.Let (some (implode (lit "v31")))
                                          (ast.App Opapp
                                            [ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_mti_collect_args"))),
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Ident («namespace».Short (implode (lit "v35")))],
                                              Ident («namespace».Short (implode (lit "v34")))])
                                          (Mat (Ident («namespace».Short (implode (lit "v31"))))
                                            [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Fn")))))
                                                      [Ident («namespace».Short (implode (lit "v38"))),
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                                        Ident («namespace».Short (implode (lit "v30"))),
                                                        ast.App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "hd")))),
                                                            ast.App Opapp
                                                              [ast.App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "clos_mti_intro_multi"))),
                                                                    Ident («namespace».Short (implode (lit "v59")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Ident («namespace».Short (implode (lit "v29"))),
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []])])),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v32"))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Fn")))))
                                              [Ident («namespace».Short (implode (lit "v38"))),
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v32")))],
                                                Ident («namespace».Short (implode (lit "v35"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_mti_intro_multi"))),
                                                            Ident («namespace».Short (implode (lit "v59")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v34"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []])]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v33"))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Fn")))))
                                        [Ident («namespace».Short (implode (lit "v38"))),
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v33")))],
                                          Ident («namespace».Short (implode (lit "v36"))),
                                          Ident («namespace».Short (implode (lit "v35"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v34"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Letrec_1")))))
                              [Pvar (implode (lit "v51")), Pvar (implode (lit "v50")), Pvar (implode (lit "v49")),
                                Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                            Mat (Ident («namespace».Short (implode (lit "v50"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Mat (Ident («namespace».Short (implode (lit "v49"))))
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Letrec_1")))))
                                              [Ident («namespace».Short (implode (lit "v51"))),
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Fun (implode (lit "v44"))
                                                          (Mat (Ident («namespace».Short (implode (lit "v44"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v43")),
                                                                    Pvar (implode (lit "v42"))],
                                                                ast.Let (some (implode (lit "v41")))
                                                                  (ast.App Opapp
                                                                    [ast.App Opapp
                                                                        [ast.App Opapp
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode
                                                                                    (lit "clos_mti_collect_args"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v59")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v43")))],
                                                                      Ident («namespace».Short (implode (lit "v42")))])
                                                                  (Mat (Ident («namespace».Short (implode (lit "v41"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v40")),
                                                                            Pvar (implode (lit "v39"))],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short (implode (lit "v40"))),
                                                                            ast.App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "hd")))),
                                                                                ast.App Opapp
                                                                                  [ast.App Opapp
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode
                                                                                              (lit
                                                                                                "clos_mti_intro_multi"))),
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v59")))],
                                                                                    Con
                                                                                      (some
                                                                                        («namespace».Short
                                                                                          (implode (lit "::"))))
                                                                                      [Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v39"))),
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          []]]]])]))])],
                                                    Ident («namespace».Short (implode (lit "v48")))],
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_mti_intro_multi"))),
                                                            Ident («namespace».Short (implode (lit "v59")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v47"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v45"))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Letrec_1")))))
                                              [Ident («namespace».Short (implode (lit "v51"))),
                                                Con (some («namespace».Short (implode (lit "None")))) [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [Ident («namespace».Short (implode (lit "v45")))],
                                                Ident («namespace».Short (implode (lit "v48"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "clos_mti_intro_multi"))),
                                                            Ident («namespace».Short (implode (lit "v59")))],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v47"))),
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []])]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v46"))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Letrec_1")))))
                                        [Ident («namespace».Short (implode (lit "v51"))),
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Ident («namespace».Short (implode (lit "v46")))],
                                          Ident («namespace».Short (implode (lit "v49"))),
                                          Ident («namespace».Short (implode (lit "v48"))),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "hd")))),
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v47"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Pvar (implode (lit "v54")), Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Op_2")))))
                                  [Ident («namespace».Short (implode (lit "v54"))),
                                    Ident («namespace».Short (implode (lit "v53"))),
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                            Ident («namespace».Short (implode (lit "v59")))],
                                        Ident («namespace».Short (implode (lit "v52")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [ast.App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                      Ident («namespace».Short (implode (lit "v59")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v58"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [ast.App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                                  ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v56"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]]],
                              ast.App Opapp
                                [ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                                      Ident («namespace».Short (implode (lit "v59")))],
                                  Ident («namespace».Short (implode (lit "v55")))]]])])]))]
    (implode (lit "clos_mti_intro_multi"))

/- HOL4: from_closProg_env_1 = write «clos_mti_intro_multi» clos_mti_intro_multi_v from_closProg_env_0 -/
def from_closProg_env_1 : sem_env v :=
  write (implode (lit "clos_mti_intro_multi")) clos_mti_intro_multi_v from_closProg_env_0

/- HOL4: clos_mti_compile_inc_v =
  Closure (merge_env from_closProg_env_1 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            Con NONE
              [App Opapp [App Opapp [Var (Short «clos_mti_intro_multi»); Var (Short «v3»)]; Var (Short «v2»)];
               Con (SOME (Short «[]»)) []])])) -/
def clos_mti_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_1 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con none
              [ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "clos_mti_intro_multi"))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                Con (some («namespace».Short (implode (lit "[]")))) []])]))

/- HOL4: from_closProg_env_2 = write «clos_mti_compile_inc» clos_mti_compile_inc_v from_closProg_env_1 -/
def from_closProg_env_2 : sem_env v :=
  write (implode (lit "clos_mti_compile_inc")) clos_mti_compile_inc_v from_closProg_env_1

/- HOL4: clos_mti_cond_mti_compile_inc_v =
  Closure (merge_env from_closProg_env_2 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v2»
       (If (Var (Short «v1»)) (App Opapp [Var (Short «clos_mti_compile_inc»); Var (Short «v2»)]) (Var (Short «id»)))) -/
def clos_mti_cond_mti_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_2 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If (Ident («namespace».Short (implode (lit "v1"))))
        (ast.App Opapp
          [Ident («namespace».Short (implode (lit "clos_mti_compile_inc"))),
            Ident («namespace».Short (implode (lit "v2")))])
        (Ident («namespace».Short (implode (lit "id"))))))

/- HOL4: from_closProg_env_3 = write «clos_mti_cond_mti_compile_inc» clos_mti_cond_mti_compile_inc_v from_closProg_env_2 -/
def from_closProg_env_3 : sem_env v :=
  write (implode (lit "clos_mti_cond_mti_compile_inc")) clos_mti_cond_mti_compile_inc_v from_closProg_env_2

/- HOL4: clos_number_renumber_code_locs_list_v =
  Recclosure (merge_env from_closProg_env_3 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_number_renumber_code_locs_list»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v10»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v10»)]; Var (Short «v8»)])
               (Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v5»)];
                          Var (Short «v7»)])
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           Con NONE [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]])]))]))]));
     («clos_number_renumber_code_locs»,«v86»,
      Fun «v87»
        (Mat (Var (Short «v87»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
             Con NONE
               [Var (Short «v86»);
                Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
             Let (SOME «v11»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v14»)])
               (Mat (Var (Short «v11»))
                  [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                    Let (SOME «v8»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v10»)];
                          Var (Short «v13»)])
                      (Mat (Var (Short «v8»))
                         [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                           Let (SOME «v5»)
                             (App Opapp
                                [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v7»)];
                                 Var (Short «v12»)])
                             (Mat (Var (Short «v5»))
                                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                  Con NONE
                                    [Var (Short «v4»);
                                     Con (SOME (Long «explorerProg» (Short «If_4»)))
                                       [Var (Short «v15»); Var (Short «v9»); Var (Short «v6»); Var (Short «v3»)]])]))]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Let (SOME «v21»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)]; Var (Short «v23»)])
               (Mat (Var (Short «v21»))
                  [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                    Let (SOME «v18»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v20»)];
                          Var (Short «v22»)])
                      (Mat (Var (Short «v18»))
                         [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                           Con NONE
                             [Var (Short «v17»);
                              Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                [Var (Short «v24»); Var (Short «v19»); Var (Short «v16»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v29»; Pvar «v28»],
             Let (SOME «v27»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v28»)])
               (Mat (Var (Short «v27»))
                  [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                    Con NONE
                      [Var (Short «v26»);
                       Con (SOME (Long «explorerProg» (Short «Raise_4»))) [Var (Short «v29»); Var (Short «v25»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
             Let (SOME «v35»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v37»)])
               (Mat (Var (Short «v35»))
                  [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                    Let (SOME «v32»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v34»)];
                          Var (Short «v36»)])
                      (Mat (Var (Short «v32»))
                         [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                           Con NONE
                             [Var (Short «v31»);
                              Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                [Var (Short «v38»); Var (Short «v33»); Var (Short «v30»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v43»; Pvar «v42»],
             Let (SOME «v41»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v42»)])
               (Mat (Var (Short «v41»))
                  [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                    Con NONE
                      [Var (Short «v40»);
                       Con (SOME (Long «explorerProg» (Short «Tick_4»))) [Var (Short «v43»); Var (Short «v39»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
             Let (SOME «v46»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)]; Var (Short «v47»)])
               (Mat (Var (Short «v46»))
                  [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                    Con NONE
                      [Var (Short «v45»);
                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v50»);
                          Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Add_2»))) []]; Var (Short «v44»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
             Let (SOME «v56»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v58»)])
               (Mat (Var (Short «v56»))
                  [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                    Let (SOME «v53»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v55»)];
                          Var (Short «v57»)])
                      (Mat (Var (Short «v53»))
                         [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                           Con NONE
                             [Var (Short «v52»);
                              Con (SOME (Long «explorerProg» (Short «App_1»)))
                                [Var (Short «v60»); Con (SOME (Short «None»)) []; Var (Short «v54»); Var (Short «v51»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»],
             Let (SOME «v63»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v64»)])
               (Mat (Var (Short «v63»))
                  [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                    Con NONE
                      [App (Arith Add IntT) [Var (Short «v62»); Lit (IntLit 2)];
                       Con (SOME (Long «explorerProg» (Short «Fn»)))
                         [Var (Short «v68»); Con (SOME (Short «Some»)) [Var (Short «v62»)]; Var (Short «v66»);
                          Var (Short «v65»); Var (Short «v61»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
               [Pvar «v79»; Pvar «v78»; Pvar «v77»; Pvar «v76»; Pvar «v75»],
             Let (SOME «v74»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v76»)]])
               (Mat (Var (Short «v74»))
                  [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                    Let (SOME «v71»)
                      (App Opapp
                         [App Opapp
                            [Var (Short «clos_number_renumber_code_locs»);
                             App (Arith Add IntT)
                               [Var (Short «v73»);
                                App (Arith Mul IntT)
                                  [Lit (IntLit 2); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v72»)]]]];
                          Var (Short «v75»)])
                      (Mat (Var (Short «v71»))
                         [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                           Con NONE
                             [Var (Short «v70»);
                              Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                [Var (Short «v79»); Con (SOME (Short «Some»)) [Var (Short «v73»)]; Var (Short «v77»);
                                 App Opapp
                                   [Var (Long «List» (Short «zip»));
                                    Con NONE
                                      [App Opapp
                                         [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                          Var (Short «v76»)]; Var (Short «v72»)]]; Var (Short «v69»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v85»; Pvar «v84»; Pvar «v83»],
             Let (SOME «v82»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)]; Var (Short «v83»)])
               (Mat (Var (Short «v82»))
                  [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                    Con NONE
                      [Var (Short «v81»);
                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v85»); Var (Short «v84»); Var (Short «v80»)]])]))]))]
    «clos_number_renumber_code_locs_list» -/
def clos_number_renumber_code_locs_list_v : v :=
  Recclosure (merge_env from_closProg_env_3 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_number_renumber_code_locs_list"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v10"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                ast.Let (some (implode (lit "v6")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v8")))])
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        ast.Let (some (implode (lit "v3")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v1")))]])]))]))])),
      (implode (lit "clos_number_renumber_code_locs"), implode (lit "v86"),
        Fun (implode (lit "v87"))
          (Mat (Ident («namespace».Short (implode (lit "v87"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v86"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                    Pvar (implode (lit "v12"))],
                ast.Let (some (implode (lit "v11")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v14")))])
                  (Mat (Ident («namespace».Short (implode (lit "v11"))))
                    [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                        ast.Let (some (implode (lit "v8")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v13")))])
                          (Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                ast.Let (some (implode (lit "v5")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v12")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "If_4")))))
                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                Ident («namespace».Short (implode (lit "v9"))),
                                                Ident («namespace».Short (implode (lit "v6"))),
                                                Ident («namespace».Short (implode (lit "v3")))]])]))]))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                ast.Let (some (implode (lit "v21")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v23")))])
                  (Mat (Ident («namespace».Short (implode (lit "v21"))))
                    [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                        ast.Let (some (implode (lit "v18")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v22")))])
                          (Mat (Ident («namespace».Short (implode (lit "v18"))))
                            [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v17"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Let_3")))))
                                      [Ident («namespace».Short (implode (lit "v24"))),
                                        Ident («namespace».Short (implode (lit "v19"))),
                                        Ident («namespace».Short (implode (lit "v16")))]])]))])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                ast.Let (some (implode (lit "v27")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v28")))])
                  (Mat (Ident («namespace».Short (implode (lit "v27"))))
                    [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v26"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v29"))),
                                Ident («namespace».Short (implode (lit "v25")))]])])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                  [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                ast.Let (some (implode (lit "v35")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v37")))])
                  (Mat (Ident («namespace».Short (implode (lit "v35"))))
                    [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                        ast.Let (some (implode (lit "v32")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  Ident («namespace».Short (implode (lit "v34")))],
                              Ident («namespace».Short (implode (lit "v36")))])
                          (Mat (Ident («namespace».Short (implode (lit "v32"))))
                            [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v31"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Handle_2")))))
                                      [Ident («namespace».Short (implode (lit "v38"))),
                                        Ident («namespace».Short (implode (lit "v33"))),
                                        Ident («namespace».Short (implode (lit "v30")))]])]))])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                  [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                ast.Let (some (implode (lit "v41")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v42")))])
                  (Mat (Ident («namespace».Short (implode (lit "v41"))))
                    [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_4")))))
                              [Ident («namespace».Short (implode (lit "v43"))),
                                Ident («namespace».Short (implode (lit "v39")))]])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                  [Pvar (implode (lit "v50")), Pvar (implode (lit "v49")), Pvar (implode (lit "v48")),
                    Pvar (implode (lit "v47"))],
                ast.Let (some (implode (lit "v46")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v47")))])
                  (Mat (Ident («namespace».Short (implode (lit "v46"))))
                    [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v45"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v50"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Add_2")))))
                                      []],
                                Ident («namespace».Short (implode (lit "v44")))]])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                  [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                    Pvar (implode (lit "v57"))],
                ast.Let (some (implode (lit "v56")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v58")))])
                  (Mat (Ident («namespace».Short (implode (lit "v56"))))
                    [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                        ast.Let (some (implode (lit "v53")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                                  Ident («namespace».Short (implode (lit "v55")))],
                              Ident («namespace».Short (implode (lit "v57")))])
                          (Mat (Ident («namespace».Short (implode (lit "v53"))))
                            [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v52"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App_1")))))
                                      [Ident («namespace».Short (implode (lit "v60"))),
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Ident («namespace».Short (implode (lit "v54"))),
                                        Ident («namespace».Short (implode (lit "v51")))]])]))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                  [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66")),
                    Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                ast.Let (some (implode (lit "v63")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v64")))])
                  (Mat (Ident («namespace».Short (implode (lit "v63"))))
                    [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                        Con none
                          [ast.App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v62"))), Lit (IntLit (int_of_num 2))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fn")))))
                              [Ident («namespace».Short (implode (lit "v68"))),
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v62")))],
                                Ident («namespace».Short (implode (lit "v66"))),
                                Ident («namespace».Short (implode (lit "v65"))),
                                Ident («namespace».Short (implode (lit "v61")))]])])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                  [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77")),
                    Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                ast.Let (some (implode (lit "v74")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "snd")))],
                          Ident («namespace».Short (implode (lit "v76")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v74"))))
                    [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                        ast.Let (some (implode (lit "v71")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  ast.App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v73"))),
                                      ast.App (Arith ast.Mul IntT)
                                        [Lit (IntLit (int_of_num 2)),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v72")))]]]],
                              Ident («namespace».Short (implode (lit "v75")))])
                          (Mat (Ident («namespace».Short (implode (lit "v71"))))
                            [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v70"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Letrec_1")))))
                                      [Ident («namespace».Short (implode (lit "v79"))),
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v73")))],
                                        Ident («namespace».Short (implode (lit "v77"))),
                                        ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "zip")))),
                                            Con none
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "fst")))],
                                                    Ident («namespace».Short (implode (lit "v76")))],
                                                Ident («namespace».Short (implode (lit "v72")))]],
                                        Ident («namespace».Short (implode (lit "v69")))]])]))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Pvar (implode (lit "v85")), Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                ast.Let (some (implode (lit "v82")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v83")))])
                  (Mat (Ident («namespace».Short (implode (lit "v82"))))
                    [(Pcon none [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v81"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v85"))),
                                Ident («namespace».Short (implode (lit "v84"))),
                                Ident («namespace».Short (implode (lit "v80")))]])]))]))]
    (implode (lit "clos_number_renumber_code_locs_list"))

/- HOL4: clos_number_renumber_code_locs_v =
  Recclosure (merge_env from_closProg_env_3 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_number_renumber_code_locs_list»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v10»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Let (SOME «v6»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v10»)]; Var (Short «v8»)])
               (Mat (Var (Short «v6»))
                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                    Let (SOME «v3»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v5»)];
                          Var (Short «v7»)])
                      (Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           Con NONE [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]])]))]))]));
     («clos_number_renumber_code_locs»,«v86»,
      Fun «v87»
        (Mat (Var (Short «v87»))
           [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
             Con NONE
               [Var (Short «v86»);
                Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)]]);
            (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
             Let (SOME «v11»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v14»)])
               (Mat (Var (Short «v11»))
                  [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                    Let (SOME «v8»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v10»)];
                          Var (Short «v13»)])
                      (Mat (Var (Short «v8»))
                         [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                           Let (SOME «v5»)
                             (App Opapp
                                [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v7»)];
                                 Var (Short «v12»)])
                             (Mat (Var (Short «v5»))
                                [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                  Con NONE
                                    [Var (Short «v4»);
                                     Con (SOME (Long «explorerProg» (Short «If_4»)))
                                       [Var (Short «v15»); Var (Short «v9»); Var (Short «v6»); Var (Short «v3»)]])]))]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Let (SOME «v21»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)]; Var (Short «v23»)])
               (Mat (Var (Short «v21»))
                  [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                    Let (SOME «v18»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v20»)];
                          Var (Short «v22»)])
                      (Mat (Var (Short «v18»))
                         [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                           Con NONE
                             [Var (Short «v17»);
                              Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                [Var (Short «v24»); Var (Short «v19»); Var (Short «v16»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v29»; Pvar «v28»],
             Let (SOME «v27»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v28»)])
               (Mat (Var (Short «v27»))
                  [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                    Con NONE
                      [Var (Short «v26»);
                       Con (SOME (Long «explorerProg» (Short «Raise_4»))) [Var (Short «v29»); Var (Short «v25»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
             Let (SOME «v35»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v37»)])
               (Mat (Var (Short «v35»))
                  [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                    Let (SOME «v32»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v34»)];
                          Var (Short «v36»)])
                      (Mat (Var (Short «v32»))
                         [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                           Con NONE
                             [Var (Short «v31»);
                              Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                [Var (Short «v38»); Var (Short «v33»); Var (Short «v30»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v43»; Pvar «v42»],
             Let (SOME «v41»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v42»)])
               (Mat (Var (Short «v41»))
                  [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                    Con NONE
                      [Var (Short «v40»);
                       Con (SOME (Long «explorerProg» (Short «Tick_4»))) [Var (Short «v43»); Var (Short «v39»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
             Let (SOME «v46»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)]; Var (Short «v47»)])
               (Mat (Var (Short «v46»))
                  [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                    Con NONE
                      [Var (Short «v45»);
                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v50»);
                          Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Add_2»))) []]; Var (Short «v44»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
             Let (SOME «v56»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v58»)])
               (Mat (Var (Short «v56»))
                  [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                    Let (SOME «v53»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v55»)];
                          Var (Short «v57»)])
                      (Mat (Var (Short «v53»))
                         [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                           Con NONE
                             [Var (Short «v52»);
                              Con (SOME (Long «explorerProg» (Short «App_1»)))
                                [Var (Short «v60»); Con (SOME (Short «None»)) []; Var (Short «v54»); Var (Short «v51»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»],
             Let (SOME «v63»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs»); Var (Short «v86»)]; Var (Short «v64»)])
               (Mat (Var (Short «v63»))
                  [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                    Con NONE
                      [App (Arith Add IntT) [Var (Short «v62»); Lit (IntLit 2)];
                       Con (SOME (Long «explorerProg» (Short «Fn»)))
                         [Var (Short «v68»); Con (SOME (Short «Some»)) [Var (Short «v62»)]; Var (Short «v66»);
                          Var (Short «v65»); Var (Short «v61»)]])]));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
               [Pvar «v79»; Pvar «v78»; Pvar «v77»; Pvar «v76»; Pvar «v75»],
             Let (SOME «v74»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v76»)]])
               (Mat (Var (Short «v74»))
                  [(Pcon NONE [Pvar «v73»; Pvar «v72»],
                    Let (SOME «v71»)
                      (App Opapp
                         [App Opapp
                            [Var (Short «clos_number_renumber_code_locs»);
                             App (Arith Add IntT)
                               [Var (Short «v73»);
                                App (Arith Mul IntT)
                                  [Lit (IntLit 2); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v72»)]]]];
                          Var (Short «v75»)])
                      (Mat (Var (Short «v71»))
                         [(Pcon NONE [Pvar «v70»; Pvar «v69»],
                           Con NONE
                             [Var (Short «v70»);
                              Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                [Var (Short «v79»); Con (SOME (Short «Some»)) [Var (Short «v73»)]; Var (Short «v77»);
                                 App Opapp
                                   [Var (Long «List» (Short «zip»));
                                    Con NONE
                                      [App Opapp
                                         [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                          Var (Short «v76»)]; Var (Short «v72»)]]; Var (Short «v69»)]])]))]));
            (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v85»; Pvar «v84»; Pvar «v83»],
             Let (SOME «v82»)
               (App Opapp
                  [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v86»)]; Var (Short «v83»)])
               (Mat (Var (Short «v82»))
                  [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                    Con NONE
                      [Var (Short «v81»);
                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                         [Var (Short «v85»); Var (Short «v84»); Var (Short «v80»)]])]))]))]
    «clos_number_renumber_code_locs» -/
def clos_number_renumber_code_locs_v : v :=
  Recclosure (merge_env from_closProg_env_3 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_number_renumber_code_locs_list"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Ident («namespace».Short (implode (lit "v10"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                ast.Let (some (implode (lit "v6")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v8")))])
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        ast.Let (some (implode (lit "v3")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v4"))),
                                        Ident («namespace».Short (implode (lit "v1")))]])]))]))])),
      (implode (lit "clos_number_renumber_code_locs"), implode (lit "v86"),
        Fun (implode (lit "v87"))
          (Mat (Ident («namespace».Short (implode (lit "v87"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v86"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                    Pvar (implode (lit "v12"))],
                ast.Let (some (implode (lit "v11")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v14")))])
                  (Mat (Ident («namespace».Short (implode (lit "v11"))))
                    [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                        ast.Let (some (implode (lit "v8")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v13")))])
                          (Mat (Ident («namespace».Short (implode (lit "v8"))))
                            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                ast.Let (some (implode (lit "v5")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v12")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "If_4")))))
                                              [Ident («namespace».Short (implode (lit "v15"))),
                                                Ident («namespace».Short (implode (lit "v9"))),
                                                Ident («namespace».Short (implode (lit "v6"))),
                                                Ident («namespace».Short (implode (lit "v3")))]])]))]))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                ast.Let (some (implode (lit "v21")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v23")))])
                  (Mat (Ident («namespace».Short (implode (lit "v21"))))
                    [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                        ast.Let (some (implode (lit "v18")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  Ident («namespace».Short (implode (lit "v20")))],
                              Ident («namespace».Short (implode (lit "v22")))])
                          (Mat (Ident («namespace».Short (implode (lit "v18"))))
                            [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v17"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Let_3")))))
                                      [Ident («namespace».Short (implode (lit "v24"))),
                                        Ident («namespace».Short (implode (lit "v19"))),
                                        Ident («namespace».Short (implode (lit "v16")))]])]))])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                ast.Let (some (implode (lit "v27")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v28")))])
                  (Mat (Ident («namespace».Short (implode (lit "v27"))))
                    [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v26"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Ident («namespace».Short (implode (lit "v29"))),
                                Ident («namespace».Short (implode (lit "v25")))]])])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                  [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                ast.Let (some (implode (lit "v35")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v37")))])
                  (Mat (Ident («namespace».Short (implode (lit "v35"))))
                    [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                        ast.Let (some (implode (lit "v32")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  Ident («namespace».Short (implode (lit "v34")))],
                              Ident («namespace».Short (implode (lit "v36")))])
                          (Mat (Ident («namespace».Short (implode (lit "v32"))))
                            [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v31"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Handle_2")))))
                                      [Ident («namespace».Short (implode (lit "v38"))),
                                        Ident («namespace».Short (implode (lit "v33"))),
                                        Ident («namespace».Short (implode (lit "v30")))]])]))])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                  [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                ast.Let (some (implode (lit "v41")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v42")))])
                  (Mat (Ident («namespace».Short (implode (lit "v41"))))
                    [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v40"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_4")))))
                              [Ident («namespace».Short (implode (lit "v43"))),
                                Ident («namespace».Short (implode (lit "v39")))]])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                  [Pvar (implode (lit "v50")), Pvar (implode (lit "v49")), Pvar (implode (lit "v48")),
                    Pvar (implode (lit "v47"))],
                ast.Let (some (implode (lit "v46")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v47")))])
                  (Mat (Ident («namespace».Short (implode (lit "v46"))))
                    [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v45"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v50"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Intop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Add_2")))))
                                      []],
                                Ident («namespace».Short (implode (lit "v44")))]])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                  [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                    Pvar (implode (lit "v57"))],
                ast.Let (some (implode (lit "v56")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v58")))])
                  (Mat (Ident («namespace».Short (implode (lit "v56"))))
                    [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                        ast.Let (some (implode (lit "v53")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                                  Ident («namespace».Short (implode (lit "v55")))],
                              Ident («namespace».Short (implode (lit "v57")))])
                          (Mat (Ident («namespace».Short (implode (lit "v53"))))
                            [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v52"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App_1")))))
                                      [Ident («namespace».Short (implode (lit "v60"))),
                                        Con (some («namespace».Short (implode (lit "None")))) [],
                                        Ident («namespace».Short (implode (lit "v54"))),
                                        Ident («namespace».Short (implode (lit "v51")))]])]))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                  [Pvar (implode (lit "v68")), Pvar (implode (lit "v67")), Pvar (implode (lit "v66")),
                    Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                ast.Let (some (implode (lit "v63")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v64")))])
                  (Mat (Ident («namespace».Short (implode (lit "v63"))))
                    [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                        Con none
                          [ast.App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v62"))), Lit (IntLit (int_of_num 2))],
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fn")))))
                              [Ident («namespace».Short (implode (lit "v68"))),
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v62")))],
                                Ident («namespace».Short (implode (lit "v66"))),
                                Ident («namespace».Short (implode (lit "v65"))),
                                Ident («namespace».Short (implode (lit "v61")))]])])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                  [Pvar (implode (lit "v79")), Pvar (implode (lit "v78")), Pvar (implode (lit "v77")),
                    Pvar (implode (lit "v76")), Pvar (implode (lit "v75"))],
                ast.Let (some (implode (lit "v74")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "snd")))],
                          Ident («namespace».Short (implode (lit "v76")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v74"))))
                    [(Pcon none [Pvar (implode (lit "v73")), Pvar (implode (lit "v72"))],
                        ast.Let (some (implode (lit "v71")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs"))),
                                  ast.App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v73"))),
                                      ast.App (Arith ast.Mul IntT)
                                        [Lit (IntLit (int_of_num 2)),
                                          ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "length")))),
                                              Ident («namespace».Short (implode (lit "v72")))]]]],
                              Ident («namespace».Short (implode (lit "v75")))])
                          (Mat (Ident («namespace».Short (implode (lit "v71"))))
                            [(Pcon none [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                Con none
                                  [Ident («namespace».Short (implode (lit "v70"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Letrec_1")))))
                                      [Ident («namespace».Short (implode (lit "v79"))),
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [Ident («namespace».Short (implode (lit "v73")))],
                                        Ident («namespace».Short (implode (lit "v77"))),
                                        ast.App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "zip")))),
                                            Con none
                                              [ast.App Opapp
                                                  [ast.App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        Ident («namespace».Short (implode (lit "fst")))],
                                                    Ident («namespace».Short (implode (lit "v76")))],
                                                Ident («namespace».Short (implode (lit "v72")))]],
                                        Ident («namespace».Short (implode (lit "v69")))]])]))])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                  [Pvar (implode (lit "v85")), Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                ast.Let (some (implode (lit "v82")))
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                          Ident («namespace».Short (implode (lit "v86")))],
                      Ident («namespace».Short (implode (lit "v83")))])
                  (Mat (Ident («namespace».Short (implode (lit "v82"))))
                    [(Pcon none [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v81"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Ident («namespace».Short (implode (lit "v85"))),
                                Ident («namespace».Short (implode (lit "v84"))),
                                Ident («namespace».Short (implode (lit "v80")))]])]))]))]
    (implode (lit "clos_number_renumber_code_locs"))

/- HOL4: from_closProg_env_4 =
  write «clos_number_renumber_code_locs_list» clos_number_renumber_code_locs_list_v
    (write «clos_number_renumber_code_locs» clos_number_renumber_code_locs_v from_closProg_env_3) -/
def from_closProg_env_4 : sem_env v :=
  write (implode (lit "clos_number_renumber_code_locs_list")) clos_number_renumber_code_locs_list_v
    (write (implode (lit "clos_number_renumber_code_locs")) clos_number_renumber_code_locs_v from_closProg_env_3)

/- HOL4: clos_number_ignore_table_v =
  Closure (merge_env from_closProg_env_4 (merge_env from_bvlProg_env_167 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Let (SOME «v3») (App Opapp [App Opapp [Var (Short «v6»); Var (Short «v7»)]; Var (Short «v5»)])
                 (Mat (Var (Short «v3»))
                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                      Con NONE [Var (Short «v2»); Con NONE [Var (Short «v1»); Var (Short «v4»)]])]))]))) -/
def clos_number_ignore_table_v : v :=
  Closure (merge_env from_closProg_env_4 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              ast.Let (some (implode (lit "v3")))
                (ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v7")))],
                    Ident («namespace».Short (implode (lit "v5")))])
                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con none
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Ident («namespace».Short (implode (lit "v4")))]])]))])))

/- HOL4: from_closProg_env_5 = write «clos_number_ignore_table» clos_number_ignore_table_v from_closProg_env_4 -/
def from_closProg_env_5 : sem_env v :=
  write (implode (lit "clos_number_ignore_table")) clos_number_ignore_table_v from_closProg_env_4

/- HOL4: clos_number_compile_inc_v =
  Closure (merge_env from_closProg_env_5 (merge_env from_bvlProg_env_167 init_env)) «v5»
    (Fun «v6»
       (Let (SOME «v4»)
          (App Opapp
             [Var (Short «misc_make_even»);
              App (Arith Add IntT)
                [Var (Short «v5»);
                 App Opapp
                   [App Opapp [Var (Short «max»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v6»)]];
                    Lit (IntLit 1)]]])
          (Let (SOME «v3»)
             (App Opapp
                [App Opapp [Var (Short «clos_number_renumber_code_locs_list»); Var (Short «v4»)]; Var (Short «v6»)])
             (Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con NONE
                    [Var (Short «v2»);
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                          [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                           Con (SOME (Long «explorerProg» (Short «Intop»)))
                             [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v5»)]];
                           Con (SOME (Short «[]»)) []]; Var (Short «v1»)]])])))) -/
def clos_number_compile_inc_v : v :=
  Closure (merge_env from_closProg_env_5 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (ast.Let (some (implode (lit "v4")))
        (ast.App Opapp
          [Ident («namespace».Short (implode (lit "misc_make_even"))),
            ast.App (Arith ast.Add IntT)
              [Ident («namespace».Short (implode (lit "v5"))),
                ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "max"))),
                        ast.App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                            Ident («namespace».Short (implode (lit "v6")))]],
                    Lit (IntLit (int_of_num 1))]]])
        (ast.Let (some (implode (lit "v3")))
          (ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_number_renumber_code_locs_list"))),
                  Ident («namespace».Short (implode (lit "v4")))],
              Ident («namespace».Short (implode (lit "v6")))])
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v2"))),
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
                                  [Ident («namespace».Short (implode (lit "v5")))]],
                            Con (some («namespace».Short (implode (lit "[]")))) []],
                        Ident («namespace».Short (implode (lit "v1")))]])]))))

/- HOL4: from_closProg_env_6 = write «clos_number_compile_inc» clos_number_compile_inc_v from_closProg_env_5 -/
def from_closProg_env_6 : sem_env v :=
  write (implode (lit "clos_number_compile_inc")) clos_number_compile_inc_v from_closProg_env_5

/- HOL4: clos_op_is_var_v =
  Closure (merge_env from_closProg_env_6 (merge_env from_bvlProg_env_167 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v8»; Pvar «v7»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v12»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def clos_op_is_var_v : v :=
  Closure (merge_env from_closProg_env_6 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pvar (implode (lit "v12")),
          ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_closProg_env_7 = write «clos_op_is_var» clos_op_is_var_v from_closProg_env_6 -/
def from_closProg_env_7 : sem_env v :=
  write (implode (lit "clos_op_is_var")) clos_op_is_var_v from_closProg_env_6

/- HOL4: clos_op_dest_const_v =
  Closure (merge_env from_closProg_env_7 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Intop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Const_2»))) [Pvar «v3»]],
         Con (SOME (Short «Some»)) [Var (Short «v3»)]); (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def clos_op_dest_const_v : v :=
  Closure (merge_env from_closProg_env_7 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                [Pvar (implode (lit "v3"))]],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_closProg_env_8 = write «clos_op_dest_const» clos_op_dest_const_v from_closProg_env_7 -/
def from_closProg_env_8 : sem_env v :=
  write (implode (lit "clos_op_dest_const")) clos_op_dest_const_v from_closProg_env_7

/- HOL4: clos_op_dest_constant_v =
  Closure (merge_env from_closProg_env_8 (merge_env from_bvlProg_env_167 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Constant»)))
              [Pcon (SOME (Long «explorerProg» (Short «Conststr»))) [Pvar «v3»]]],
         Con (SOME (Short «Some»)) [Con (SOME (Long «explorerProg» (Short «Str»))) [Var (Short «v3»)]]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Constant»)))
              [Pcon (SOME (Long «explorerProg» (Short «Constint»))) [Pvar «v6»]]],
         Con (SOME (Short «Some»)) [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Var (Short «v6»)]]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Constant»)))
              [Pcon (SOME (Long «explorerProg» (Short «Constword64»))) [Pvar «v9»]]],
         Con (SOME (Short «Some»)) [Con (SOME (Long «explorerProg» (Short «W64»))) [Var (Short «v9»)]]);
        (Pvar «v12»,Con (SOME (Short «None»)) [])]) -/
def clos_op_dest_constant_v : v :=
  Closure (merge_env from_closProg_env_8 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Conststr")))))
                    [Pvar (implode (lit "v3"))]]],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Str")))))
                [Ident («namespace».Short (implode (lit "v3")))]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                    [Pvar (implode (lit "v6"))]]],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Int_1")))))
                [Ident («namespace».Short (implode (lit "v6")))]]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                [Pcon
                    (some
                      («namespace».Long (implode (lit "explorerProg"))
                        («namespace».Short (implode (lit "Constword64")))))
                    [Pvar (implode (lit "v9"))]]],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "W64")))))
                [Ident («namespace».Short (implode (lit "v9")))]]),
        (Pvar (implode (lit "v12")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_closProg_env_9 = write «clos_op_dest_constant» clos_op_dest_constant_v from_closProg_env_8 -/
def from_closProg_env_9 : sem_env v :=
  write (implode (lit "clos_op_dest_constant")) clos_op_dest_constant_v from_closProg_env_8

/- HOL4: clos_op_dest_cons_v =
  Closure (merge_env from_closProg_env_9 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v3»]],Con (SOME (Short «Some»)) [Var (Short «v3»)]);
        (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def clos_op_dest_cons_v : v :=
  Closure (merge_env from_closProg_env_9 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                [Pvar (implode (lit "v3"))]],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_closProg_env_10 = write «clos_op_dest_cons» clos_op_dest_cons_v from_closProg_env_9 -/
def from_closProg_env_10 : sem_env v :=
  write (implode (lit "clos_op_dest_cons")) clos_op_dest_cons_v from_closProg_env_9

/- HOL4: clos_op_dest_elemat_v =
  Closure (merge_env from_closProg_env_10 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Elemat»))) [Pvar «v3»]],Con (SOME (Short «Some»)) [Var (Short «v3»)]);
        (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def clos_op_dest_elemat_v : v :=
  Closure (merge_env from_closProg_env_10 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                [Pvar (implode (lit "v3"))]],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_closProg_env_11 = write «clos_op_dest_elemat» clos_op_dest_elemat_v from_closProg_env_10 -/
def from_closProg_env_11 : sem_env v :=
  write (implode (lit "clos_op_dest_elemat")) clos_op_dest_elemat_v from_closProg_env_10

/- HOL4: clos_op_dest_tageq_v =
  Closure (merge_env from_closProg_env_11 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v3»]],Con (SOME (Short «Some»)) [Var (Short «v3»)]);
        (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def clos_op_dest_tageq_v : v :=
  Closure (merge_env from_closProg_env_11 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                [Pvar (implode (lit "v3"))]],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_closProg_env_12 = write «clos_op_dest_tageq» clos_op_dest_tageq_v from_closProg_env_11 -/
def from_closProg_env_12 : sem_env v :=
  write (implode (lit "clos_op_dest_tageq")) clos_op_dest_tageq_v from_closProg_env_11

/- HOL4: clos_op_dest_leneq_v =
  Closure (merge_env from_closProg_env_12 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Leneq_1»))) [Pvar «v3»]],
         Con (SOME (Short «Some»)) [Var (Short «v3»)]); (Pvar «v6»,Con (SOME (Short «None»)) [])]) -/
def clos_op_dest_leneq_v : v :=
  Closure (merge_env from_closProg_env_12 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                [Pvar (implode (lit "v3"))]],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v3")))]),
        (Pvar (implode (lit "v6")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_closProg_env_13 = write «clos_op_dest_leneq» clos_op_dest_leneq_v from_closProg_env_12 -/
def from_closProg_env_13 : sem_env v :=
  write (implode (lit "clos_op_dest_leneq")) clos_op_dest_leneq_v from_closProg_env_12

/- HOL4: clos_op_dest_tagleneq_v =
  Closure (merge_env from_closProg_env_13 (merge_env from_bvlProg_env_167 init_env)) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Long «explorerProg» (Short «Blockop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v8»; Pvar «v7»]],
         Con (SOME (Short «Some»)) [Con NONE [Var (Short «v8»); Var (Short «v7»)]]);
        (Pvar «v12»,Con (SOME (Short «None»)) [])]) -/
def clos_op_dest_tagleneq_v : v :=
  Closure (merge_env from_closProg_env_13 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pcon
                (some
                  («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq_1")))))
                [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))]],
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))]]),
        (Pvar (implode (lit "v12")), Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_closProg_env_14 = write «clos_op_dest_tagleneq» clos_op_dest_tagleneq_v from_closProg_env_13 -/
def from_closProg_env_14 : sem_env v :=
  write (implode (lit "clos_op_dest_tagleneq")) clos_op_dest_tagleneq_v from_closProg_env_13

/- HOL4: clos_op_dest_op_v =
  Closure (merge_env from_closProg_env_14 (merge_env from_bvlProg_env_167 init_env)) «v20»
    (Fun «v21»
       (Mat (Var (Short «v21»))
          [(Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v15»; Pvar «v13»; Pvar «v12»],
            Mat (App Opapp [Var (Short «v20»); Var (Short «v13»)])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                Con (SOME (Short «Some»)) [Con NONE [Var (Short «v11»); Var (Short «v12»)]])]);
           (Pvar «v19»,Con (SOME (Short «None»)) [])])) -/
def clos_op_dest_op_v : v :=
  Closure (merge_env from_closProg_env_14 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v20"))
    (Fun (implode (lit "v21"))
      (Mat (Ident («namespace».Short (implode (lit "v21"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
              [Pvar (implode (lit "v15")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            Mat
              (ast.App Opapp
                [Ident («namespace».Short (implode (lit "v20"))), Ident («namespace».Short (implode (lit "v13")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v12")))]])]),
          (Pvar (implode (lit "v19")), Con (some («namespace».Short (implode (lit "None")))) [])]))

/- HOL4: from_closProg_env_15 = write «clos_op_dest_op» clos_op_dest_op_v from_closProg_env_14 -/
def from_closProg_env_15 : sem_env v :=
  write (implode (lit "clos_op_dest_op")) clos_op_dest_op_v from_closProg_env_14

/- HOL4: clos_op_dest_op_nil_v =
  Closure (merge_env from_closProg_env_15 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v5»
       (Mat (App Opapp [App Opapp [Var (Short «clos_op_dest_op»); Var (Short «v4»)]; Var (Short «v5»)])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v1»)])
                  (Con (SOME (Short «Some»)) [Var (Short «v2»)]) (Con (SOME (Short «None»)) []))])])) -/
def clos_op_dest_op_nil_v : v :=
  Closure (merge_env from_closProg_env_15 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_op_dest_op"))),
                Ident («namespace».Short (implode (lit "v4")))],
            Ident («namespace».Short (implode (lit "v5")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  ast.If
                    (ast.App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                        Ident («namespace».Short (implode (lit "v1")))])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v2")))])
                    (Con (some («namespace».Short (implode (lit "None")))) []))])]))

/- HOL4: from_closProg_env_16 = write «clos_op_dest_op_nil» clos_op_dest_op_nil_v from_closProg_env_15 -/
def from_closProg_env_16 : sem_env v :=
  write (implode (lit "clos_op_dest_op_nil")) clos_op_dest_op_nil_v from_closProg_env_15

/- HOL4: clos_op_makebool_v =
  Closure (merge_env from_closProg_env_16 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op_2»)))
       [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
        Con (SOME (Long «explorerProg» (Short «Blockop»)))
          [Con (SOME (Long «explorerProg» (Short «Cons_1»))) [If (Var (Short «v1»)) (Lit (IntLit 1)) (Lit (IntLit 0))]];
        Con (SOME (Short «[]»)) []]) -/
def clos_op_makebool_v : v :=
  Closure (merge_env from_closProg_env_16 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
      [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1"))))) [],
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
              [ast.If (Ident («namespace».Short (implode (lit "v1")))) (Lit (IntLit (int_of_num 1)))
                  (Lit (IntLit (int_of_num 0)))]],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_closProg_env_17 = write «clos_op_makebool» clos_op_makebool_v from_closProg_env_16 -/
def from_closProg_env_17 : sem_env v :=
  write (implode (lit "clos_op_makebool")) clos_op_makebool_v from_closProg_env_16

/- HOL4: clos_op_eq_direct_const_v =
  Closure (merge_env from_closProg_env_17 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v5»
       (Mat
          (App Opapp [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_const»)]; Var (Short «v4»)])
          [(Pcon (SOME (Short «None»)) [],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_const»)]; Var (Short «v5»)])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                        [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                           [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Var (Short «v1»)]]];
                      Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]])]);
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_const»)]; Var (Short «v5»)])
              [(Pcon (SOME (Short «None»)) [],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                        [Con (SOME (Long «explorerProg» (Short «Equalconst»)))
                           [Con (SOME (Long «explorerProg» (Short «Int_1»))) [Var (Short «v3»)]]];
                      Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                Con (SOME (Short «Some»))
                  [App Opapp
                     [Var (Short «clos_op_makebool»); App (Test Equal IntT) [Var (Short «v3»); Var (Short «v2»)]]])])])) -/
def clos_op_eq_direct_const_v : v :=
  Closure (merge_env from_closProg_env_17 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                Ident («namespace».Short (implode (lit "clos_op_dest_const")))],
            Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                      Ident («namespace».Short (implode (lit "clos_op_dest_const")))],
                  Ident («namespace».Short (implode (lit "v5")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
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
                                    [Ident («namespace».Short (implode (lit "v1")))]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                      Ident («namespace».Short (implode (lit "clos_op_dest_const")))],
                  Ident («namespace».Short (implode (lit "v5")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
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
                                    [Ident («namespace».Short (implode (lit "v3")))]]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                          ast.App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2")))]]])])]))

/- HOL4: from_closProg_env_18 = write «clos_op_eq_direct_const» clos_op_eq_direct_const_v from_closProg_env_17 -/
def from_closProg_env_18 : sem_env v :=
  write (implode (lit "clos_op_eq_direct_const")) clos_op_eq_direct_const_v from_closProg_env_17

/- HOL4: clos_op_eq_direct_constant_v =
  Closure (merge_env from_closProg_env_18 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v5»
       (Mat
          (App Opapp
             [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_constant»)]; Var (Short «v4»)])
          [(Pcon (SOME (Short «None»)) [],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_constant»)]; Var (Short «v5»)])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                        [Con (SOME (Long «explorerProg» (Short «Equalconst»))) [Var (Short «v1»)]];
                      Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]])]);
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_constant»)]; Var (Short «v5»)])
              [(Pcon (SOME (Short «None»)) [],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                        [Con (SOME (Long «explorerProg» (Short «Equalconst»))) [Var (Short «v3»)]];
                      Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                Con (SOME (Short «Some»))
                  [App Opapp [Var (Short «clos_op_makebool»); App Equality [Var (Short «v2»); Var (Short «v3»)]]])])])) -/
def clos_op_eq_direct_constant_v : v :=
  Closure (merge_env from_closProg_env_18 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                Ident («namespace».Short (implode (lit "clos_op_dest_constant")))],
            Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                      Ident («namespace».Short (implode (lit "clos_op_dest_constant")))],
                  Ident («namespace».Short (implode (lit "v5")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Equalconst")))))
                                [Ident («namespace».Short (implode (lit "v1")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                      Ident («namespace».Short (implode (lit "clos_op_dest_constant")))],
                  Ident («namespace».Short (implode (lit "v5")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Equalconst")))))
                                [Ident («namespace».Short (implode (lit "v3")))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                          ast.App Equality
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v3")))]]])])]))

/- HOL4: from_closProg_env_19 = write «clos_op_eq_direct_constant» clos_op_eq_direct_constant_v from_closProg_env_18 -/
def from_closProg_env_19 : sem_env v :=
  write (implode (lit "clos_op_eq_direct_constant")) clos_op_eq_direct_constant_v from_closProg_env_18

/- HOL4: clos_op_eq_direct_nil_v =
  Closure (merge_env from_closProg_env_19 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v5»
       (Mat
          (App Opapp [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_cons»)]; Var (Short «v4»)])
          [(Pcon (SOME (Short «None»)) [],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_cons»)]; Var (Short «v5»)])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                        [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Var (Short «v1»); Lit (IntLit 0)]];
                      Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]])]);
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_cons»)]; Var (Short «v5»)])
              [(Pcon (SOME (Short «None»)) [],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Blockop»)))
                        [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Var (Short «v3»); Lit (IntLit 0)]];
                      Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                Con (SOME (Short «Some»))
                  [App Opapp
                     [Var (Short «clos_op_makebool»); App (Test Equal IntT) [Var (Short «v3»); Var (Short «v2»)]]])])])) -/
def clos_op_eq_direct_nil_v : v :=
  Closure (merge_env from_closProg_env_19 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
            Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                      Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                  Ident («namespace».Short (implode (lit "v5")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tagleneq_1")))))
                                [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]])]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                      Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                  Ident («namespace».Short (implode (lit "v5")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "None_1")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Blockop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Tagleneq_1")))))
                                [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                          ast.App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Ident («namespace».Short (implode (lit "v2")))]]])])]))

/- HOL4: from_closProg_env_20 = write «clos_op_eq_direct_nil» clos_op_eq_direct_nil_v from_closProg_env_19 -/
def from_closProg_env_20 : sem_env v :=
  write (implode (lit "clos_op_eq_direct_nil")) clos_op_eq_direct_nil_v from_closProg_env_19

/- HOL4: clos_op_eq_direct_v =
  Closure (merge_env from_closProg_env_20 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v4»
       (Mat (App Opapp [App Opapp [Var (Short «clos_op_eq_direct_const»); Var (Short «v3»)]; Var (Short «v4»)])
          [(Pcon (SOME (Short «None»)) [],
            Mat (App Opapp [App Opapp [Var (Short «clos_op_eq_direct_constant»); Var (Short «v3»)]; Var (Short «v4»)])
              [(Pcon (SOME (Short «None»)) [],
                App Opapp [App Opapp [Var (Short «clos_op_eq_direct_nil»); Var (Short «v3»)]; Var (Short «v4»)]);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)])]);
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],Con (SOME (Short «Some»)) [Var (Short «v2»)])])) -/
def clos_op_eq_direct_v : v :=
  Closure (merge_env from_closProg_env_20 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_op_eq_direct_const"))),
                Ident («namespace».Short (implode (lit "v3")))],
            Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_eq_direct_constant"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v4")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_op_eq_direct_nil"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v4")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v1")))])]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v2")))])]))

/- HOL4: from_closProg_env_21 = write «clos_op_eq_direct» clos_op_eq_direct_v from_closProg_env_20 -/
def from_closProg_env_21 : sem_env v :=
  write (implode (lit "clos_op_eq_direct")) clos_op_eq_direct_v from_closProg_env_20

/- HOL4: clos_op_eq_pure_list_v =
  Recclosure (merge_env from_closProg_env_21 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_op_eq_pure_list»,«v17»,
      Mat (Var (Short «v17»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Nil»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
          Mat (Var (Short «v15»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v16»))
                [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                  Mat (App Opapp [App Opapp [Var (Short «clos_op_eq_direct»); Var (Short «v12»)]; Var (Short «v11»)])
                    [(Pcon (SOME (Short «None»)) [],
                      Mat
                        (App Opapp
                           [App Opapp [Var (Short «clos_op_dest_op»); Var (Short «clos_op_dest_cons»)];
                            Var (Short «v12»)])
                        [(Pcon (SOME (Short «None»)) [],
                          Mat
                            (App Opapp
                               [App Opapp [Var (Short «clos_op_dest_op»); Var (Short «clos_op_dest_cons»)];
                                Var (Short «v11»)])
                            [(Pcon (SOME (Short «None»)) [],
                              Con (SOME (Short «List»))
                                [Con (SOME (Short «::»))
                                   [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                      [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                       Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                         [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []];
                                       Con (SOME (Short «::»))
                                         [Var (Short «v12»);
                                          Con (SOME (Short «::»)) [Var (Short «v11»); Con (SOME (Short «[]»)) []]]];
                                    Con (SOME (Short «[]»)) []]]);
                             (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                              App Opapp
                                [Var (Short «clos_op_eq_pure_list»);
                                 Con (SOME (Short «::»))
                                   [Con NONE [Var (Short «v11»); Var (Short «v12»)]; Con (SOME (Short «[]»)) []]])]);
                         (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                          Mat (Var (Short «v9»))
                            [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                              Mat
                                (App Opapp
                                   [App Opapp [Var (Short «clos_op_dest_op»); Var (Short «clos_op_dest_cons»)];
                                    Var (Short «v11»)])
                                [(Pcon (SOME (Short «None»)) [],
                                  Con (SOME (Short «Append»))
                                    [Con (SOME (Short «List»))
                                       [Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                             [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                              Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                [Con (SOME (Long «explorerProg» (Short «Tagleneq_1»)))
                                                   [Var (Short «v8»);
                                                    App Opapp [Var (Long «List» (Short «length»)); Var (Short «v7»)]]];
                                              Con (SOME (Short «::»)) [Var (Short «v11»); Con (SOME (Short «[]»)) []]];
                                           Con (SOME (Short «[]»)) []]];
                                     App Opapp
                                       [Var (Short «clos_op_eq_pure_list»);
                                        App Opapp
                                          [App Opapp
                                             [Var (Long «List» (Short «mapi»));
                                              Fun «v3»
                                                (Fun «v2»
                                                   (Con NONE
                                                      [Var (Short «v2»);
                                                       Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                                         [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                                          Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                            [Con (SOME (Long «explorerProg» (Short «Elemat»)))
                                                               [Var (Short «v3»)]];
                                                          Con (SOME (Short «::»))
                                                            [Var (Short «v11»); Con (SOME (Short «[]»)) []]]]))];
                                           App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v7»)]]]]);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                                  Mat (Var (Short «v6»))
                                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                      If
                                        (Log Orelse
                                           (App (Arith Not BoolT)
                                              [App (Test Equal IntT) [Var (Short «v8»); Var (Short «v5»)]])
                                           (App (Arith Not BoolT)
                                              [App (Test Equal IntT)
                                                 [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v7»)];
                                                  App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]]]))
                                        (Con (SOME (Short «List»))
                                           [Con (SOME (Short «::»))
                                              [App Opapp
                                                 [Var (Short «clos_op_makebool»);
                                                  App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
                                               Con (SOME (Short «[]»)) []]])
                                        (App Opapp
                                           [Var (Short «clos_op_eq_pure_list»);
                                            App Opapp
                                              [Var (Long «List» (Short «zip»));
                                               Con NONE
                                                 [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v7»)];
                                                  App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v4»)]]]]))])])])]);
                     (Pcon (SOME (Short «Some»)) [Pvar «v10»],
                      Con (SOME (Short «List»))
                        [Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]])])]);
             (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
              Con (SOME (Short «Append»))
                [App Opapp
                   [Var (Short «clos_op_eq_pure_list»);
                    Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]];
                 App Opapp
                   [Var (Short «clos_op_eq_pure_list»); Con (SOME (Short «::»)) [Var (Short «v14»); Var (Short «v13»)]]])])])]
    «clos_op_eq_pure_list» -/
def clos_op_eq_pure_list_v : v :=
  Recclosure (merge_env from_closProg_env_21 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_op_eq_pure_list"), implode (lit "v17"),
        Mat (Ident («namespace».Short (implode (lit "v17"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Nil")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              Mat (Ident («namespace».Short (implode (lit "v15"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v16"))))
                      [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          Mat
                            (ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_op_eq_direct"))),
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v11")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Mat
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_op_dest_op"))),
                                          Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                                      Ident («namespace».Short (implode (lit "v12")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      Mat
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_op_dest_op"))),
                                                Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                                            Ident («namespace».Short (implode (lit "v11")))])
                                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "List"))))
                                              [Con (some («namespace».Short (implode (lit "::"))))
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
                                                              («namespace».Short (implode (lit "Blockop")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Equal_2")))))
                                                              []],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v12"))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Ident («namespace».Short (implode (lit "v11"))),
                                                                Con (some («namespace».Short (implode (lit "[]"))))
                                                                  []]]],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
                                          (Pcon (some («namespace».Short (implode (lit "Some"))))
                                              [Pvar (implode (lit "v1"))],
                                            ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_op_eq_pure_list"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v11"))),
                                                        Ident («namespace».Short (implode (lit "v12")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]])]),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                                      Mat (Ident («namespace».Short (implode (lit "v9"))))
                                        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                            Mat
                                              (ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident («namespace».Short (implode (lit "clos_op_dest_op"))),
                                                      Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                                                  Ident («namespace».Short (implode (lit "v11")))])
                                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                  Con (some («namespace».Short (implode (lit "Append"))))
                                                    [Con (some («namespace».Short (implode (lit "List"))))
                                                        [Con (some («namespace».Short (implode (lit "::"))))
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
                                                                        («namespace».Short (implode (lit "Blockop")))))
                                                                    [Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Tagleneq_1")))))
                                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                                          ast.App Opapp
                                                                            [Ident
                                                                                («namespace».Long (implode (lit "List"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "length")))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v7")))]]],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v11"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]],
                                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "clos_op_eq_pure_list"))),
                                                          ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "mapi")))),
                                                                  Fun (implode (lit "v3"))
                                                                    (Fun (implode (lit "v2"))
                                                                      (Con none
                                                                        [Ident («namespace».Short (implode (lit "v2"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Op_2")))))
                                                                            [Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "None_1")))))
                                                                                [],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Blockop")))))
                                                                                [Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "explorerProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Elemat")))))
                                                                                    [Ident
                                                                                        («namespace».Short
                                                                                          (implode (lit "v3")))]],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "::"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v11"))),
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Short
                                                                                        (implode (lit "[]"))))
                                                                                    []]]]))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "rev")))),
                                                                  Ident («namespace».Short (implode (lit "v7")))]]]]),
                                                (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                    [Pvar (implode (lit "v6"))],
                                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                        ast.If
                                                          (Log Orelse
                                                            (ast.App (Arith ast.Not BoolT)
                                                              [ast.App (Test ast.Equal IntT)
                                                                  [Ident («namespace».Short (implode (lit "v8"))),
                                                                    Ident («namespace».Short (implode (lit "v5")))]])
                                                            (ast.App (Arith ast.Not BoolT)
                                                              [ast.App (Test ast.Equal IntT)
                                                                  [ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short
                                                                              (implode (lit "length")))),
                                                                        Ident («namespace».Short (implode (lit "v7")))],
                                                                    ast.App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "List"))
                                                                            («namespace».Short
                                                                              (implode (lit "length")))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v4")))]]]))
                                                          (Con (some («namespace».Short (implode (lit "List"))))
                                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                                [ast.App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "clos_op_makebool"))),
                                                                      ast.App (Test (Compare Lt) IntT)
                                                                        [Lit (IntLit (int_of_num 0)),
                                                                          Lit (IntLit (int_of_num 0))]],
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]])
                                                          (ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "clos_op_eq_pure_list"))),
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "zip")))),
                                                                  Con none
                                                                    [ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "rev")))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v7")))],
                                                                      ast.App Opapp
                                                                        [Ident
                                                                            («namespace».Long (implode (lit "List"))
                                                                              («namespace».Short
                                                                                (implode (lit "rev")))),
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v4")))]]]]))])])])]),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v10"))],
                                Con (some («namespace».Short (implode (lit "List"))))
                                  [Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v10"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]])])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Con (some («namespace».Short (implode (lit "Append"))))
                      [ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_op_eq_pure_list"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v16"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_op_eq_pure_list"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v14"))),
                                Ident («namespace».Short (implode (lit "v13")))]]])])])]
    (implode (lit "clos_op_eq_pure_list"))

/- HOL4: from_closProg_env_22 = write «clos_op_eq_pure_list» clos_op_eq_pure_list_v from_closProg_env_21 -/
def from_closProg_env_22 : sem_env v :=
  write (implode (lit "clos_op_eq_pure_list")) clos_op_eq_pure_list_v from_closProg_env_21

/- HOL4: clos_op_cons_op_v =
  Closure (merge_env from_closProg_env_22 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (Mat (App Opapp [Var (Short «clos_op_dest_elemat»); Var (Short «v7»)])
             [(Pcon (SOME (Short «None»)) [],
               Mat (App Opapp [Var (Short «clos_op_dest_tagleneq»); Var (Short «v7»)])
                 [(Pcon (SOME (Short «None»)) [],
                   Mat (App Opapp [Var (Short «clos_op_dest_tageq»); Var (Short «v7»)])
                     [(Pcon (SOME (Short «None»)) [],
                       Mat (App Opapp [Var (Short «clos_op_dest_leneq»); Var (Short «v7»)])
                         [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                          (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                           Con (SOME (Short «Some»))
                             [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v9»);
                                 App Opapp
                                   [Var (Short «clos_op_makebool»);
                                    App (Test Equal IntT)
                                      [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v9»)];
                                       Var (Short «v1»)]]]])]);
                      (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                       Con (SOME (Short «Some»))
                         [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                            [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v9»);
                             App Opapp
                               [Var (Short «clos_op_makebool»);
                                App (Test Equal IntT) [Var (Short «v2»); Var (Short «v8»)]]]])]);
                  (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                   Mat (Var (Short «v5»))
                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                       Con (SOME (Short «Some»))
                         [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                            [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v9»);
                             App Opapp
                               [Var (Short «clos_op_makebool»);
                                Log Andalso (App (Test Equal IntT) [Var (Short «v4»); Var (Short «v8»)])
                                  (App (Test Equal IntT)
                                     [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v9»)];
                                      Var (Short «v3»)])]]])])]);
              (Pcon (SOME (Short «Some»)) [Pvar «v6»],
               If
                 (App (Test (Compare Lt) IntT)
                    [Var (Short «v6»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v9»)]])
                 (Con (SOME (Short «Some»))
                    [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                       [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v9»);
                        Con (SOME (Long «explorerProg» (Short «Var_3»)))
                          [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                           App (Arith Sub IntT)
                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v9»)];
                              App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]]]]])
                 (Con (SOME (Short «None»)) []))]))) -/
def clos_op_cons_op_v : v :=
  Closure (merge_env from_closProg_env_22 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (Mat
          (ast.App Opapp
            [Ident («namespace».Short (implode (lit "clos_op_dest_elemat"))),
              Ident («namespace».Short (implode (lit "v7")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Mat
                (ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_op_dest_tagleneq"))),
                    Ident («namespace».Short (implode (lit "v7")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Mat
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_op_dest_tageq"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Mat
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_op_dest_leneq"))),
                                Ident («namespace».Short (implode (lit "v7")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Let_3")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Ident («namespace».Short (implode (lit "v9"))),
                                        ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                                            ast.App (Test ast.Equal IntT)
                                              [ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v9")))],
                                                Ident («namespace».Short (implode (lit "v1")))]]]])]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v9"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                                      ast.App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Ident («namespace».Short (implode (lit "v8")))]]]])]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                          Con (some («namespace».Short (implode (lit "Some"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Let_3")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Ident («namespace».Short (implode (lit "v9"))),
                                  ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                                      Log Andalso
                                        (ast.App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Ident («namespace».Short (implode (lit "v8")))])
                                        (ast.App (Test ast.Equal IntT)
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v3")))])]]])])]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
              ast.If
                (ast.App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "v6"))),
                    ast.App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v9")))]])
                (Con (some («namespace».Short (implode (lit "Some"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v9"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_3")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.App (Arith ast.Sub IntT)
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "length")))),
                                    Ident («namespace».Short (implode (lit "v9")))],
                                ast.App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))]]]]])
                (Con (some («namespace».Short (implode (lit "None")))) []))])))

/- HOL4: from_closProg_env_23 = write «clos_op_cons_op» clos_op_cons_op_v from_closProg_env_22 -/
def from_closProg_env_23 : sem_env v :=
  write (implode (lit "clos_op_cons_op")) clos_op_cons_op_v from_closProg_env_22

/- HOL4: clos_op_dest_op_consts_v =
  Closure (merge_env from_closProg_env_23 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v4»
       (Mat
          (App Opapp [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_const»)]; Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_const»)]; Var (Short «v4»)])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                Con (SOME (Short «Some»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]])])])) -/
def clos_op_dest_op_consts_v : v :=
  Closure (merge_env from_closProg_env_23 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                Ident («namespace».Short (implode (lit "clos_op_dest_const")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Mat
              (ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                      Ident («namespace».Short (implode (lit "clos_op_dest_const")))],
                  Ident («namespace».Short (implode (lit "v4")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]])])]))

/- HOL4: from_closProg_env_24 = write «clos_op_dest_op_consts» clos_op_dest_op_consts_v from_closProg_env_23 -/
def from_closProg_env_24 : sem_env v :=
  write (implode (lit "clos_op_dest_op_consts")) clos_op_dest_op_consts_v from_closProg_env_23

/- HOL4: clos_op_dont_lift_v =
  Closure (merge_env from_closProg_env_24 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Mat (App Opapp [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_const»)]; Var (Short «v4»)])
       [(Pcon (SOME (Short «None»)) [],
         Mat
           (App Opapp [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_cons»)]; Var (Short «v4»)])
           [(Pcon (SOME (Short «None»)) [],
             Mat
               (App Opapp
                  [App Opapp [Var (Short «clos_op_dest_op_nil»); Var (Short «clos_op_dest_constant»)]; Var (Short «v4»)])
               [(Pcon (SOME (Short «None»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
            (Pcon (SOME (Short «Some»)) [Pvar «v2»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Short «Some»)) [Pvar «v3»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def clos_op_dont_lift_v : v :=
  Closure (merge_env from_closProg_env_24 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Mat
      (ast.App Opapp
        [ast.App Opapp
            [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
              Ident («namespace».Short (implode (lit "clos_op_dest_const")))],
          Ident («namespace».Short (implode (lit "v4")))])
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Mat
            (ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                    Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                Ident («namespace».Short (implode (lit "v4")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Mat
                  (ast.App Opapp
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_op_dest_op_nil"))),
                          Ident («namespace».Short (implode (lit "clos_op_dest_constant")))],
                      Ident («namespace».Short (implode (lit "v4")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_closProg_env_25 = write «clos_op_dont_lift» clos_op_dont_lift_v from_closProg_env_24 -/
def from_closProg_env_25 : sem_env v :=
  write (implode (lit "clos_op_dont_lift")) clos_op_dont_lift_v from_closProg_env_24

/- HOL4: clos_op_lift_exps_v =
  Recclosure (merge_env from_closProg_env_25 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_op_lift_exps»,«v26»,
      Fun «v27»
        (Fun «v28»
           (Mat (Var (Short «v26»))
              [(Pcon (SOME (Short «[]»)) [],
                Con NONE [Con (SOME (Short «[]»)) []; Con NONE [Var (Short «v27»); Var (Short «v28»)]]);
               (Pcon (SOME (Short «::»)) [Pvar «v25»; Pvar «v24»],
                If (App Opapp [Var (Short «clos_op_dont_lift»); Var (Short «v25»)])
                  (Let (SOME «v5»)
                     (App Opapp
                        [App Opapp [App Opapp [Var (Short «clos_op_lift_exps»); Var (Short «v24»)]; Var (Short «v27»)];
                         Var (Short «v28»)])
                     (Mat (Var (Short «v5»))
                        [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                          Mat (Var (Short «v3»))
                            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                              Con NONE
                                [Con (SOME (Short «::»)) [Var (Short «v25»); Var (Short «v4»)];
                                 Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]))
                  (Mat
                     (App Opapp
                        [App Opapp [Var (Short «clos_op_dest_op»); Var (Short «clos_op_dest_cons»)]; Var (Short «v25»)])
                     [(Pcon (SOME (Short «None»)) [],
                       Let (SOME «v10»)
                         (App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «clos_op_lift_exps»); Var (Short «v24»)];
                                App (Arith Add IntT) [Var (Short «v27»); Lit (IntLit 1)]];
                             App ListAppend
                               [Var (Short «v28»);
                                Con (SOME (Short «::»)) [Var (Short «v25»); Con (SOME (Short «[]»)) []]]])
                         (Mat (Var (Short «v10»))
                            [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                              Mat (Var (Short «v8»))
                                [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                  Con NONE
                                    [Con (SOME (Short «::»))
                                       [Con (SOME (Long «explorerProg» (Short «Var_3»)))
                                          [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v27»)];
                                        Var (Short «v9»)]; Con NONE [Var (Short «v7»); Var (Short «v6»)]])])]));
                      (Pcon (SOME (Short «Some»)) [Pvar «v23»],
                       Mat (Var (Short «v23»))
                         [(Pcon NONE [Pvar «v22»; Pvar «v21»],
                           Let (SOME «v20»)
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «clos_op_lift_exps»); Var (Short «v21»)]; Var (Short «v27»)];
                                 Var (Short «v28»)])
                             (Mat (Var (Short «v20»))
                                [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                  Mat (Var (Short «v18»))
                                    [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                      Let (SOME «v15»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «clos_op_lift_exps»); Var (Short «v24»)];
                                               Var (Short «v17»)]; Var (Short «v16»)])
                                        (Mat (Var (Short «v15»))
                                           [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                             Mat (Var (Short «v13»))
                                               [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                                                 Con NONE
                                                   [Con (SOME (Short «::»))
                                                      [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                                         [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                                          Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                                            [Con (SOME (Long «explorerProg» (Short «Cons_1»)))
                                                               [Var (Short «v22»)]]; Var (Short «v19»)];
                                                       Var (Short «v14»)];
                                                    Con NONE [Var (Short «v12»); Var (Short «v11»)]])])]))])]))])]))])))]
    «clos_op_lift_exps» -/
def clos_op_lift_exps_v : v :=
  Recclosure (merge_env from_closProg_env_25 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_op_lift_exps"), implode (lit "v26"),
        Fun (implode (lit "v27"))
          (Fun (implode (lit "v28"))
            (Mat (Ident («namespace».Short (implode (lit "v26"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v27"))),
                          Ident («namespace».Short (implode (lit "v28")))]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                  ast.If
                    (ast.App Opapp
                      [Ident («namespace».Short (implode (lit "clos_op_dont_lift"))),
                        Ident («namespace».Short (implode (lit "v25")))])
                    (ast.Let (some (implode (lit "v5")))
                      (ast.App Opapp
                        [ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_lift_exps"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v27")))],
                          Ident («namespace».Short (implode (lit "v28")))])
                      (Mat (Ident («namespace».Short (implode (lit "v5"))))
                        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                            Mat (Ident («namespace».Short (implode (lit "v3"))))
                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v25"))),
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Ident («namespace».Short (implode (lit "v1")))]])])]))
                    (Mat
                      (ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_op_dest_op"))),
                              Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                          Ident («namespace».Short (implode (lit "v25")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          ast.Let (some (implode (lit "v10")))
                            (ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_op_lift_exps"))),
                                        Ident («namespace».Short (implode (lit "v24")))],
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v27"))), Lit (IntLit (int_of_num 1))]],
                                ast.App ListAppend
                                  [Ident («namespace».Short (implode (lit "v28"))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v25"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]])
                            (Mat (Ident («namespace».Short (implode (lit "v10"))))
                              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                                    [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_3")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Ident («namespace».Short (implode (lit "v27")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Ident («namespace».Short (implode (lit "v6")))]])])])),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                          Mat (Ident («namespace».Short (implode (lit "v23"))))
                            [(Pcon none [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                ast.Let (some (implode (lit "v20")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_op_lift_exps"))),
                                              Ident («namespace».Short (implode (lit "v21")))],
                                          Ident («namespace».Short (implode (lit "v27")))],
                                      Ident («namespace».Short (implode (lit "v28")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v20"))))
                                    [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                                        Mat (Ident («namespace».Short (implode (lit "v18"))))
                                          [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                              ast.Let (some (implode (lit "v15")))
                                                (ast.App Opapp
                                                  [ast.App Opapp
                                                      [ast.App Opapp
                                                          [Ident
                                                              («namespace».Short (implode (lit "clos_op_lift_exps"))),
                                                            Ident («namespace».Short (implode (lit "v24")))],
                                                        Ident («namespace».Short (implode (lit "v17")))],
                                                    Ident («namespace».Short (implode (lit "v16")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                  [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v13"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                                                            Con none
                                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Op_2")))))
                                                                      [Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "None_1")))))
                                                                          [],
                                                                        Con
                                                                          (some
                                                                            («namespace».Long
                                                                              (implode (lit "explorerProg"))
                                                                              («namespace».Short
                                                                                (implode (lit "Blockop")))))
                                                                          [Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "explorerProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Cons_1")))))
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v22")))]],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v19")))],
                                                                    Ident («namespace».Short (implode (lit "v14")))],
                                                                Con none
                                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                                    Ident
                                                                      («namespace».Short
                                                                        (implode (lit "v11")))]])])]))])]))])]))])))]
    (implode (lit "clos_op_lift_exps"))

/- HOL4: from_closProg_env_26 = write «clos_op_lift_exps» clos_op_lift_exps_v from_closProg_env_25 -/
def from_closProg_env_26 : sem_env v :=
  write (implode (lit "clos_op_lift_exps")) clos_op_lift_exps_v from_closProg_env_25

/- HOL4: clos_op_conjlist_v =
  Recclosure (merge_env from_closProg_env_26 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_op_conjlist»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],
          App Opapp [Var (Short «clos_op_makebool»); App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v3»))
            [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
             (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
              Con (SOME (Long «explorerProg» (Short «If_4»)))
                [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v4»);
                 App Opapp
                   [Var (Short «clos_op_conjlist»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]];
                 App Opapp
                   [Var (Short «clos_op_makebool»); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]])])])]
    «clos_op_conjlist» -/
def clos_op_conjlist_v : v :=
  Recclosure (merge_env from_closProg_env_26 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_op_conjlist"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                  ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v4")))),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Ident («namespace».Short (implode (lit "v4"))),
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_op_conjlist"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                            ast.App (Test (Compare Lt) IntT)
                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]])])])]
    (implode (lit "clos_op_conjlist"))

/- HOL4: from_closProg_env_27 = write «clos_op_conjlist» clos_op_conjlist_v from_closProg_env_26 -/
def from_closProg_env_27 : sem_env v :=
  write (implode (lit "clos_op_conjlist")) clos_op_conjlist_v from_closProg_env_26

/- HOL4: clos_op_eq_pure_v =
  Closure (merge_env from_closProg_env_27 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «clos_op_conjlist»);
           App Opapp
             [Var (Short «append»);
              App Opapp
                [Var (Short «clos_op_eq_pure_list»);
                 Con (SOME (Short «::»)) [Con NONE [Var (Short «v1»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]])) -/
def clos_op_eq_pure_v : v :=
  Closure (merge_env from_closProg_env_27 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.App Opapp
        [Ident («namespace».Short (implode (lit "clos_op_conjlist"))),
          ast.App Opapp
            [Ident («namespace».Short (implode (lit "append"))),
              ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_op_eq_pure_list"))),
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: from_closProg_env_28 = write «clos_op_eq_pure» clos_op_eq_pure_v from_closProg_env_27 -/
def from_closProg_env_28 : sem_env v :=
  write (implode (lit "clos_op_eq_pure")) clos_op_eq_pure_v from_closProg_env_27

/- HOL4: clos_op_eq_any_v =
  Closure (merge_env from_closProg_env_28 (merge_env from_bvlProg_env_167 init_env)) «v10»
    (Fun «v9»
       (Mat
          (App Opapp
             [App Opapp
                [App Opapp
                   [Var (Short «clos_op_lift_exps»);
                    Con (SOME (Short «::»))
                      [Var (Short «v10»); Con (SOME (Short «::»)) [Var (Short «v9»); Con (SOME (Short «[]»)) []]]];
                 Lit (IntLit 0)]; Con (SOME (Short «[]»)) []])
          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v7»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con (SOME (Short «Some»))
                          [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                             [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v1»);
                              App Opapp [App Opapp [Var (Short «clos_op_eq_pure»); Var (Short «v6»)]; Var (Short «v4»)]]])])])])])) -/
def clos_op_eq_any_v : v :=
  Closure (merge_env from_closProg_env_28 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v9"))
      (Mat
        (ast.App Opapp
          [ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_op_lift_exps"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v10"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v9"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []]]],
                Lit (IntLit (int_of_num 0))],
            Con (some («namespace».Short (implode (lit "[]")))) []])
        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v7"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Let_3")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v1"))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_op_eq_pure"))),
                                              Ident («namespace».Short (implode (lit "v6")))],
                                          Ident («namespace».Short (implode (lit "v4")))]]])])])])]))

/- HOL4: from_closProg_env_29 = write «clos_op_eq_any» clos_op_eq_any_v from_closProg_env_28 -/
def from_closProg_env_29 : sem_env v :=
  write (implode (lit "clos_op_eq_any")) clos_op_eq_any_v from_closProg_env_28

/- HOL4: clos_op_eq_op_v =
  Closure (merge_env from_closProg_env_29 (merge_env from_bvlProg_env_167 init_env)) «v2»
    (Fun «v3»
       (If
          (Log Andalso (App Opapp [Var (Short «clos_op_is_var»); Var (Short «v2»)])
             (App Opapp [Var (Short «clos_op_is_var»); Var (Short «v3»)])) (Con (SOME (Short «None»)) [])
          (Mat (App Opapp [App Opapp [Var (Short «clos_op_eq_direct»); Var (Short «v2»)]; Var (Short «v3»)])
             [(Pcon (SOME (Short «None»)) [],
               App Opapp [App Opapp [Var (Short «clos_op_eq_any»); Var (Short «v2»)]; Var (Short «v3»)]);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)])]))) -/
def clos_op_eq_op_v : v :=
  Closure (merge_env from_closProg_env_29 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (ast.If
        (Log Andalso
          (ast.App Opapp
            [Ident («namespace».Short (implode (lit "clos_op_is_var"))),
              Ident («namespace».Short (implode (lit "v2")))])
          (ast.App Opapp
            [Ident («namespace».Short (implode (lit "clos_op_is_var"))),
              Ident («namespace».Short (implode (lit "v3")))]))
        (Con (some («namespace».Short (implode (lit "None")))) [])
        (Mat
          (ast.App Opapp
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_op_eq_direct"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v3")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_eq_any"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Some"))))
                [Ident («namespace».Short (implode (lit "v1")))])])))

/- HOL4: from_closProg_env_30 = write «clos_op_eq_op» clos_op_eq_op_v from_closProg_env_29 -/
def from_closProg_env_30 : sem_env v :=
  write (implode (lit "clos_op_eq_op")) clos_op_eq_op_v from_closProg_env_29

/- HOL4: clos_op_makeint_v =
  Closure (merge_env from_closProg_env_30 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Con (SOME (Long «explorerProg» (Short «Op_2»)))
       [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
        Con (SOME (Long «explorerProg» (Short «Intop»)))
          [Con (SOME (Long «explorerProg» (Short «Const_2»))) [Var (Short «v1»)]]; Con (SOME (Short «[]»)) []]) -/
def clos_op_makeint_v : v :=
  Closure (merge_env from_closProg_env_30 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
      [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1"))))) [],
        Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
          [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
              [Ident («namespace».Short (implode (lit "v1")))]],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_closProg_env_31 = write «clos_op_makeint» clos_op_makeint_v from_closProg_env_30 -/
def from_closProg_env_31 : sem_env v :=
  write (implode (lit "clos_op_makeint")) clos_op_makeint_v from_closProg_env_30

/- HOL4: clos_op_int_op_v =
  Closure (merge_env from_closProg_env_31 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v1»
       (Fun «v2»
          (If
             (App Equality
                [Var (Short «v3»);
                 Con (SOME (Long «explorerProg» (Short «Intop»))) [Con (SOME (Long «explorerProg» (Short «Add_2»))) []]])
             (Con (SOME (Short «Some»))
                [App Opapp [Var (Short «clos_op_makeint»); App (Arith Add IntT) [Var (Short «v2»); Var (Short «v1»)]]])
             (If
                (App Equality
                   [Var (Short «v3»);
                    Con (SOME (Long «explorerProg» (Short «Intop»)))
                      [Con (SOME (Long «explorerProg» (Short «Sub_2»))) []]])
                (Con (SOME (Short «Some»))
                   [App Opapp [Var (Short «clos_op_makeint»); App (Arith Sub IntT) [Var (Short «v2»); Var (Short «v1»)]]])
                (If
                   (App Equality
                      [Var (Short «v3»);
                       Con (SOME (Long «explorerProg» (Short «Intop»)))
                         [Con (SOME (Long «explorerProg» (Short «Mult»))) []]])
                   (Con (SOME (Short «Some»))
                      [App Opapp
                         [Var (Short «clos_op_makeint»); App (Arith Mul IntT) [Var (Short «v2»); Var (Short «v1»)]]])
                   (If
                      (App Equality
                         [Var (Short «v3»);
                          Con (SOME (Long «explorerProg» (Short «Intop»)))
                            [Con (SOME (Long «explorerProg» (Short «Div_2»))) []]])
                      (Con (SOME (Short «Some»))
                         [App Opapp
                            [Var (Short «clos_op_makeint»);
                             If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
                               (App (Arith (Div RoundDown) IntT) [Var (Short «v2»); Var (Short «v1»)])]])
                      (If
                         (App Equality
                            [Var (Short «v3»);
                             Con (SOME (Long «explorerProg» (Short «Intop»)))
                               [Con (SOME (Long «explorerProg» (Short «Mod»))) []]])
                         (Con (SOME (Short «Some»))
                            [App Opapp
                               [Var (Short «clos_op_makeint»);
                                If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Var (Short «v1»)])]])
                         (If
                            (App Equality
                               [Var (Short «v3»);
                                Con (SOME (Long «explorerProg» (Short «Intop»)))
                                  [Con (SOME (Long «explorerProg» (Short «Less_2»))) []]])
                            (Con (SOME (Short «Some»))
                               [App Opapp
                                  [Var (Short «clos_op_makebool»);
                                   App (Test (Compare Lt) IntT) [Var (Short «v2»); Var (Short «v1»)]]])
                            (If
                               (App Equality
                                  [Var (Short «v3»);
                                   Con (SOME (Long «explorerProg» (Short «Intop»)))
                                     [Con (SOME (Long «explorerProg» (Short «Lesseq»))) []]])
                               (Con (SOME (Short «Some»))
                                  [App Opapp
                                     [Var (Short «clos_op_makebool»);
                                      App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v1»)]]])
                               (If
                                  (App Equality
                                     [Var (Short «v3»);
                                      Con (SOME (Long «explorerProg» (Short «Intop»)))
                                        [Con (SOME (Long «explorerProg» (Short «Greater_1»))) []]])
                                  (Con (SOME (Short «Some»))
                                     [App Opapp
                                        [Var (Short «clos_op_makebool»);
                                         App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)]]])
                                  (If
                                     (App Equality
                                        [Var (Short «v3»);
                                         Con (SOME (Long «explorerProg» (Short «Intop»)))
                                           [Con (SOME (Long «explorerProg» (Short «Greatereq»))) []]])
                                     (Con (SOME (Short «Some»))
                                        [App Opapp
                                           [Var (Short «clos_op_makebool»);
                                            App (Test (Compare Leq) IntT) [Var (Short «v1»); Var (Short «v2»)]]])
                                     (If
                                        (App Equality
                                           [Var (Short «v3»);
                                            Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                              [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []]])
                                        (Con (SOME (Short «Some»))
                                           [App Opapp
                                              [Var (Short «clos_op_makebool»);
                                               App (Test Equal IntT) [Var (Short «v2»); Var (Short «v1»)]]])
                                        (Con (SOME (Short «None»)) []))))))))))))) -/
def clos_op_int_op_v : v :=
  Closure (merge_env from_closProg_env_31 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v2"))
        (ast.If
          (ast.App Equality
            [Ident («namespace».Short (implode (lit "v3"))),
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                    []]])
          (Con (some («namespace».Short (implode (lit "Some"))))
            [ast.App Opapp
                [Ident («namespace».Short (implode (lit "clos_op_makeint"))),
                  ast.App (Arith ast.Add IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]]])
          (ast.If
            (ast.App Equality
              [Ident («namespace».Short (implode (lit "v3"))),
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                      []]])
            (Con (some («namespace».Short (implode (lit "Some"))))
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_op_makeint"))),
                    ast.App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (ast.If
              (ast.App Equality
                [Ident («namespace».Short (implode (lit "v3"))),
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                        []]])
              (Con (some («namespace».Short (implode (lit "Some"))))
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_makeint"))),
                      ast.App (Arith ast.Mul IntT)
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (ast.If
                (ast.App Equality
                  [Ident («namespace».Short (implode (lit "v3"))),
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Div_2")))))
                          []]])
                (Con (some («namespace».Short (implode (lit "Some"))))
                  [ast.App Opapp
                      [Ident («namespace».Short (implode (lit "clos_op_makeint"))),
                        ast.If
                          (ast.App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0)))
                          (ast.App (Arith (ast.Div RoundDown) IntT)
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))])]])
                (ast.If
                  (ast.App Equality
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Mod")))))
                            []]])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_op_makeint"))),
                          ast.If
                            (ast.App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
                            (Lit (IntLit (int_of_num 0)))
                            (ast.App (Arith (ast.Mod RoundDown) IntT)
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))])]])
                  (ast.If
                    (ast.App Equality
                      [Ident («namespace».Short (implode (lit "v3"))),
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Intop")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Less_2")))))
                              []]])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [ast.App Opapp
                          [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                            ast.App (Test (Compare Lt) IntT)
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (ast.If
                      (ast.App Equality
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Intop")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Lesseq")))))
                                []]])
                      (Con (some («namespace».Short (implode (lit "Some"))))
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                              ast.App (Test (Compare Leq) IntT)
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]]])
                      (ast.If
                        (ast.App Equality
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Intop")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Greater_1")))))
                                  []]])
                        (Con (some («namespace».Short (implode (lit "Some"))))
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                                ast.App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "v1"))),
                                    Ident («namespace».Short (implode (lit "v2")))]]])
                        (ast.If
                          (ast.App Equality
                            [Ident («namespace».Short (implode (lit "v3"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Intop")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Greatereq")))))
                                    []]])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                                  ast.App (Test (Compare Leq) IntT)
                                    [Ident («namespace».Short (implode (lit "v1"))),
                                      Ident («namespace».Short (implode (lit "v2")))]]])
                          (ast.If
                            (ast.App Equality
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Blockop")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Equal_2")))))
                                      []]])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_op_makebool"))),
                                    ast.App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Ident («namespace».Short (implode (lit "v1")))]]])
                            (Con (some («namespace».Short (implode (lit "None")))) [])))))))))))))

/- HOL4: from_closProg_env_32 = write «clos_op_int_op» clos_op_int_op_v from_closProg_env_31 -/
def from_closProg_env_32 : sem_env v :=
  write (implode (lit "clos_op_int_op")) clos_op_int_op_v from_closProg_env_31

/- HOL4: clos_op_smartop'_v =
  Closure (merge_env from_closProg_env_32 (merge_env from_bvlProg_env_167 init_env)) «v14»
    (Fun «v13»
       (Fun «v15»
          (Mat (Var (Short «v15»))
             [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
              (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
               Mat (Var (Short «v11»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Mat
                     (App Opapp
                        [App Opapp [Var (Short «clos_op_dest_op»); Var (Short «clos_op_dest_cons»)]; Var (Short «v12»)])
                     [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                      (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                       Mat (Var (Short «v3»))
                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                           App Opapp
                             [App Opapp [App Opapp [Var (Short «clos_op_cons_op»); Var (Short «v13»)]; Var (Short «v2»)];
                              Var (Short «v1»)])])]);
                  (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                   Mat (Var (Short «v9»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Mat
                         (App Opapp
                            [App Opapp [Var (Short «clos_op_dest_op_consts»); Var (Short «v12»)]; Var (Short «v10»)])
                         [(Pcon (SOME (Short «None»)) [],
                           If
                             (App Equality
                                [Var (Short «v13»);
                                 Con (SOME (Long «explorerProg» (Short «Blockop»)))
                                   [Con (SOME (Long «explorerProg» (Short «Equal_2»))) []]])
                             (App Opapp [App Opapp [Var (Short «clos_op_eq_op»); Var (Short «v12»)]; Var (Short «v10»)])
                             (Con (SOME (Short «None»)) []));
                          (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                           Mat (Var (Short «v6»))
                             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                               App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «clos_op_int_op»); Var (Short «v13»)]; Var (Short «v5»)];
                                  Var (Short «v4»)])])]);
                      (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],Con (SOME (Short «None»)) [])])])]))) -/
def clos_op_smartop'_v : v :=
  Closure (merge_env from_closProg_env_32 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v13"))
      (Fun (implode (lit "v15"))
        (Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "None")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Mat (Ident («namespace».Short (implode (lit "v11"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat
                      (ast.App Opapp
                        [ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_op_dest_op"))),
                              Ident («namespace».Short (implode (lit "clos_op_dest_cons")))],
                          Ident («namespace».Short (implode (lit "v12")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                ast.App Opapp
                                  [ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_op_cons_op"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v1")))])])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Mat
                            (ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_op_dest_op_consts"))),
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v10")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                ast.If
                                  (ast.App Equality
                                    [Ident («namespace».Short (implode (lit "v13"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Blockop")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Equal_2")))))
                                            []]])
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_op_eq_op"))),
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v10")))])
                                  (Con (some («namespace».Short (implode (lit "None")))) [])),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                                Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [ast.App Opapp
                                                [Ident («namespace».Short (implode (lit "clos_op_int_op"))),
                                                  Ident («namespace».Short (implode (lit "v13")))],
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v4")))])])]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Con (some («namespace».Short (implode (lit "None")))) [])])])])))

/- HOL4: from_closProg_env_33 = write «clos_op_smartop'» clos_op_smartop'_v from_closProg_env_32 -/
def from_closProg_env_33 : sem_env v :=
  write (implode (lit "clos_op_smartop'")) clos_op_smartop'_v from_closProg_env_32

/- HOL4: clos_op_smartop_v =
  Closure (merge_env from_closProg_env_33 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v2»
       (Fun «v4»
          (Mat
             (App Opapp
                [App Opapp [App Opapp [Var (Short «clos_op_smartop'»); Var (Short «v3»)]; Var (Short «v2»)];
                 Var (Short «v4»)])
             [(Pcon (SOME (Short «None»)) [],
               Con (SOME (Long «explorerProg» (Short «Op_2»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v4»)]);
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]))) -/
def clos_op_smartop_v : v :=
  Closure (merge_env from_closProg_env_33 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v4"))
        (Mat
          (ast.App Opapp
            [ast.App Opapp
                [ast.App Opapp
                    [Ident («namespace».Short (implode (lit "clos_op_smartop'"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v4")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                  Ident («namespace».Short (implode (lit "v4")))]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              Ident («namespace».Short (implode (lit "v1"))))])))

/- HOL4: from_closProg_env_34 = write «clos_op_smartop» clos_op_smartop_v from_closProg_env_33 -/
def from_closProg_env_34 : sem_env v :=
  write (implode (lit "clos_op_smartop")) clos_op_smartop_v from_closProg_env_33

/- HOL4: clos_known_merge_tup_v =
  Recclosure (merge_env from_closProg_env_34 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_known_merge_tup»,«v49»,
      Mat (Var (Short «v49»))
        [(Pcon NONE [Pvar «v48»; Pvar «v47»],
          Mat (Var (Short «v48»))
            [(Pcon (SOME (Long «from_labProg» (Short «Closnoinline»))) [Pvar «v11»; Pvar «v10»],
              Mat (Var (Short «v47»))
                [(Pcon (SOME (Long «from_labProg» (Short «Closnoinline»))) [Pvar «v2»; Pvar «v1»],
                  If
                    (Log Andalso (App (Test Equal IntT) [Var (Short «v11»); Var (Short «v2»)])
                       (App (Test Equal IntT) [Var (Short «v10»); Var (Short «v1»)]))
                    (Con (SOME (Long «from_labProg» (Short «Closnoinline»))) [Var (Short «v11»); Var (Short «v10»)])
                    (Con (SOME (Long «from_labProg» (Short «Other»))) []));
                 (Pcon (SOME (Long «from_labProg» (Short «Clos»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Tuple»))) [Pvar «v8»; Pvar «v7»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Int»))) [Pvar «v9»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Other»))) [],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Impossible»))) [],
                  Con (SOME (Long «from_labProg» (Short «Closnoinline»))) [Var (Short «v11»); Var (Short «v10»)])]);
             (Pcon (SOME (Long «from_labProg» (Short «Clos»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
              Mat (Var (Short «v47»))
                [(Pcon (SOME (Long «from_labProg» (Short «Closnoinline»))) [Pvar «v13»; Pvar «v12»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Clos»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»; Pvar «v14»],
                  If
                    (Log Andalso
                       (Log Andalso
                          (Log Andalso (App (Test Equal IntT) [Var (Short «v24»); Var (Short «v17»)])
                             (App (Test Equal IntT) [Var (Short «v23»); Var (Short «v16»)]))
                          (App Equality [Var (Short «v22»); Var (Short «v15»)]))
                       (App (Test Equal IntT) [Var (Short «v21»); Var (Short «v14»)]))
                    (Con (SOME (Long «from_labProg» (Short «Clos»)))
                       [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»); Var (Short «v21»)])
                    (Con (SOME (Long «from_labProg» (Short «Other»))) []));
                 (Pcon (SOME (Long «from_labProg» (Short «Tuple»))) [Pvar «v19»; Pvar «v18»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Int»))) [Pvar «v20»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Other»))) [],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Impossible»))) [],
                  Con (SOME (Long «from_labProg» (Short «Clos»)))
                    [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»); Var (Short «v21»)])]);
             (Pcon (SOME (Long «from_labProg» (Short «Tuple»))) [Pvar «v36»; Pvar «v35»],
              Mat (Var (Short «v47»))
                [(Pcon (SOME (Long «from_labProg» (Short «Closnoinline»))) [Pvar «v26»; Pvar «v25»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Clos»))) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Tuple»))) [Pvar «v33»; Pvar «v32»],
                  If
                    (Log Andalso
                       (App (Test Equal IntT)
                          [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v35»)];
                           App Opapp [Var (Long «List» (Short «length»)); Var (Short «v32»)]])
                       (App (Test Equal IntT) [Var (Short «v36»); Var (Short «v33»)]))
                    (Con (SOME (Long «from_labProg» (Short «Tuple»)))
                       [Var (Short «v36»);
                        App Opapp
                          [App Opapp
                             [Var (Long «List» (Short «map»));
                              Fun «v31» (App Opapp [Var (Short «clos_known_merge_tup»); Var (Short «v31»)])];
                           App Opapp [Var (Long «List» (Short «zip»)); Con NONE [Var (Short «v35»); Var (Short «v32»)]]]])
                    (Con (SOME (Long «from_labProg» (Short «Other»))) []));
                 (Pcon (SOME (Long «from_labProg» (Short «Int»))) [Pvar «v34»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Other»))) [],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Impossible»))) [],
                  Con (SOME (Long «from_labProg» (Short «Tuple»))) [Var (Short «v36»); Var (Short «v35»)])]);
             (Pcon (SOME (Long «from_labProg» (Short «Int»))) [Pvar «v46»],
              Mat (Var (Short «v47»))
                [(Pcon (SOME (Long «from_labProg» (Short «Closnoinline»))) [Pvar «v38»; Pvar «v37»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Clos»))) [Pvar «v42»; Pvar «v41»; Pvar «v40»; Pvar «v39»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Tuple»))) [Pvar «v44»; Pvar «v43»],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Int»))) [Pvar «v45»],
                  If (App (Test Equal IntT) [Var (Short «v46»); Var (Short «v45»)])
                    (Con (SOME (Long «from_labProg» (Short «Int»))) [Var (Short «v46»)])
                    (Con (SOME (Long «from_labProg» (Short «Other»))) []));
                 (Pcon (SOME (Long «from_labProg» (Short «Other»))) [],
                  Con (SOME (Long «from_labProg» (Short «Other»))) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Impossible»))) [],
                  Con (SOME (Long «from_labProg» (Short «Int»))) [Var (Short «v46»)])]);
             (Pcon (SOME (Long «from_labProg» (Short «Other»))) [],Con (SOME (Long «from_labProg» (Short «Other»))) []);
             (Pcon (SOME (Long «from_labProg» (Short «Impossible»))) [],Var (Short «v47»))])])] «clos_known_merge_tup» -/
def clos_known_merge_tup_v : v :=
  Recclosure (merge_env from_closProg_env_34 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_known_merge_tup"), implode (lit "v49"),
        Mat (Ident («namespace».Short (implode (lit "v49"))))
          [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
              Mat (Ident («namespace».Short (implode (lit "v48"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Closnoinline")))))
                      [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                    Mat (Ident («namespace».Short (implode (lit "v47"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Closnoinline")))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          ast.If
                            (Log Andalso
                              (ast.App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v11"))),
                                  Ident («namespace».Short (implode (lit "v2")))])
                              (ast.App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v10"))),
                                  Ident («namespace».Short (implode (lit "v1")))]))
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Closnoinline")))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v10")))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Other")))))
                              [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Clos")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                              Pvar (implode (lit "v3"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Tuple")))))
                            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Int")))))
                            [Pvar (implode (lit "v9"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Impossible")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Closnoinline")))))
                            [Ident («namespace».Short (implode (lit "v11"))),
                              Ident («namespace».Short (implode (lit "v10")))])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Clos")))))
                      [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                        Pvar (implode (lit "v21"))],
                    Mat (Ident («namespace».Short (implode (lit "v47"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Closnoinline")))))
                            [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Clos")))))
                            [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15")),
                              Pvar (implode (lit "v14"))],
                          ast.If
                            (Log Andalso
                              (Log Andalso
                                (Log Andalso
                                  (ast.App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v24"))),
                                      Ident («namespace».Short (implode (lit "v17")))])
                                  (ast.App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v23"))),
                                      Ident («namespace».Short (implode (lit "v16")))]))
                                (ast.App Equality
                                  [Ident («namespace».Short (implode (lit "v22"))),
                                    Ident («namespace».Short (implode (lit "v15")))]))
                              (ast.App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v21"))),
                                  Ident («namespace».Short (implode (lit "v14")))]))
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Clos")))))
                              [Ident («namespace».Short (implode (lit "v24"))),
                                Ident («namespace».Short (implode (lit "v23"))),
                                Ident («namespace».Short (implode (lit "v22"))),
                                Ident («namespace».Short (implode (lit "v21")))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Other")))))
                              [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Tuple")))))
                            [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Int")))))
                            [Pvar (implode (lit "v20"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Impossible")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Clos")))))
                            [Ident («namespace».Short (implode (lit "v24"))),
                              Ident («namespace».Short (implode (lit "v23"))),
                              Ident («namespace».Short (implode (lit "v22"))),
                              Ident («namespace».Short (implode (lit "v21")))])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Tuple")))))
                      [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                    Mat (Ident («namespace».Short (implode (lit "v47"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Closnoinline")))))
                            [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Clos")))))
                            [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                              Pvar (implode (lit "v27"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Tuple")))))
                            [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                          ast.If
                            (Log Andalso
                              (ast.App (Test ast.Equal IntT)
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v35")))],
                                  ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v32")))]])
                              (ast.App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v36"))),
                                  Ident («namespace».Short (implode (lit "v33")))]))
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Tuple")))))
                              [Ident («namespace».Short (implode (lit "v36"))),
                                ast.App Opapp
                                  [ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Fun (implode (lit "v31"))
                                          (ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_known_merge_tup"))),
                                              Ident («namespace».Short (implode (lit "v31")))])],
                                    ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "zip")))),
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v35"))),
                                            Ident («namespace».Short (implode (lit "v32")))]]]])
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Other")))))
                              [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Int")))))
                            [Pvar (implode (lit "v34"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Impossible")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Tuple")))))
                            [Ident («namespace».Short (implode (lit "v36"))),
                              Ident («namespace».Short (implode (lit "v35")))])]),
                  (Pcon
                      (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Int")))))
                      [Pvar (implode (lit "v46"))],
                    Mat (Ident («namespace».Short (implode (lit "v47"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Closnoinline")))))
                            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Clos")))))
                            [Pvar (implode (lit "v42")), Pvar (implode (lit "v41")), Pvar (implode (lit "v40")),
                              Pvar (implode (lit "v39"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Tuple")))))
                            [Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Int")))))
                            [Pvar (implode (lit "v45"))],
                          ast.If
                            (ast.App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v46"))),
                                Ident («namespace».Short (implode (lit "v45")))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Int")))))
                              [Ident («namespace».Short (implode (lit "v46")))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Other")))))
                              [])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            []),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Impossible")))))
                            [],
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Int")))))
                            [Ident («namespace».Short (implode (lit "v46")))])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                      [],
                    Con
                      (some
                        («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                      []),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "Impossible")))))
                      [],
                    Ident («namespace».Short (implode (lit "v47"))))])])]
    (implode (lit "clos_known_merge_tup"))

/- HOL4: from_closProg_env_35 = write «clos_known_merge_tup» clos_known_merge_tup_v from_closProg_env_34 -/
def from_closProg_env_35 : sem_env v :=
  write (implode (lit "clos_known_merge_tup")) clos_known_merge_tup_v from_closProg_env_34

/- HOL4: clos_known_merge_v =
  Closure (merge_env from_closProg_env_35 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (Fun «v2» (App Opapp [Var (Short «clos_known_merge_tup»); Con NONE [Var (Short «v1»); Var (Short «v2»)]])) -/
def clos_known_merge_v : v :=
  Closure (merge_env from_closProg_env_35 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.App Opapp
        [Ident («namespace».Short (implode (lit "clos_known_merge_tup"))),
          Con none [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: from_closProg_env_36 = write «clos_known_merge» clos_known_merge_v from_closProg_env_35 -/
def from_closProg_env_36 : sem_env v :=
  write (implode (lit "clos_known_merge")) clos_known_merge_v from_closProg_env_35

/- HOL4: <pretty text omitted: 107379 term nodes> -/
def clos_known_known_op_v : v :=
  Closure (merge_env from_closProg_env_36 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v107"))
    (Fun (implode (lit "v108"))
      (Fun (implode (lit "v109"))
        (Mat (Ident («namespace».Short (implode (lit "v107"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
                [Pvar (implode (lit "v1"))],
              Con none
                [Con
                    (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                    [],
                  Ident («namespace».Short (implode (lit "v109")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
                [Pvar (implode (lit "v2"))],
              Con none
                [Con
                    (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                    [],
                  Ident («namespace».Short (implode (lit "v109")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
                [Pvar (implode (lit "v6"))],
              Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Const_2")))))
                      [Pvar (implode (lit "v3"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Int")))))
                          [Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Add_2")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sub_2")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mult")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Div_2")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mod")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Less_2")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lesseq")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Greater_1")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Greatereq")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Issmallnum")))))
                      [Pvar (implode (lit "v4"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Smallnum")))))
                      [Pvar (implode (lit "v5"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))])]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
                [Pvar (implode (lit "v7"))],
              Con none
                [Con
                    (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                    [],
                  Ident («namespace».Short (implode (lit "v109")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
                [Pvar (implode (lit "v20"))],
              Mat (Ident («namespace».Short (implode (lit "v20"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                      [Pvar (implode (lit "v8"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Tuple")))))
                          [Ident («namespace».Short (implode (lit "v8"))),
                            Ident («namespace».Short (implode (lit "v108")))],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                      [Pvar (implode (lit "v9"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Tagleneq_1")))))
                      [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                      [Pvar (implode (lit "v12"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                      [Pvar (implode (lit "v13"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Lengthblock")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Booltest")))))
                      [Pvar (implode (lit "v14"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Boolnot")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Boundscheckblock")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Consextend")))))
                      [Pvar (implode (lit "v15"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Fromlist")))))
                      [Pvar (implode (lit "v16"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Listappend")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constant")))))
                      [Pvar (implode (lit "v17"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Polycompare")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Ptrequal")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Equalconst")))))
                      [Pvar (implode (lit "v18"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                      [Pvar (implode (lit "v19"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))])]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
                [Pvar (implode (lit "v27"))],
              Mat (Ident («namespace».Short (implode (lit "v27"))))
                [(Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                      [Pvar (implode (lit "v22"))],
                    ast.If
                      (ast.App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                          Ident («namespace».Short (implode (lit "v108")))])
                      (Mat
                        (ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            Ident («namespace».Short (implode (lit "v109")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con none
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "Other")))))
                                  [],
                                Ident («namespace».Short (implode (lit "v109")))]),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v21"))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v21"))),
                                Ident («namespace».Short (implode (lit "v109")))])])
                      (Con none
                        [Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Other")))))
                            [],
                          Ident («namespace».Short (implode (lit "v109")))])),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Setglobal")))))
                      [Pvar (implode (lit "v26"))],
                    Mat (Ident («namespace».Short (implode (lit "v108"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Other")))))
                                [],
                              Ident («namespace».Short (implode (lit "v109")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                          Mat
                            (ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                    Ident («namespace».Short (implode (lit "v26")))],
                                Ident («namespace».Short (implode (lit "v109")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Other")))))
                                      [],
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            Ident («namespace».Short (implode (lit "v25")))],
                                        Ident («namespace».Short (implode (lit "v109")))]]),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v23"))],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Other")))))
                                      [],
                                    ast.App Opapp
                                      [ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                Ident («namespace».Short (implode (lit "v26")))],
                                            ast.App Opapp
                                              [ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_known_merge"))),
                                                    Ident («namespace».Short (implode (lit "v23")))],
                                                Ident («namespace».Short (implode (lit "v25")))]],
                                        Ident («namespace».Short (implode (lit "v109")))]])])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Allocglobal")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Globalsptr")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Setglobalsptr")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))])]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
                [Pvar (implode (lit "v105"))],
              Mat (Ident («namespace».Short (implode (lit "v105"))))
                [(Pcon
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ref")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Update")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El_1")))))
                      [],
                    Mat (Ident («namespace».Short (implode (lit "v108"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Other")))))
                                [],
                              Ident («namespace».Short (implode (lit "v109")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                          Mat (Ident («namespace».Short (implode (lit "v95"))))
                            [(Pcon
                                  (some
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "Closnoinline")))))
                                  [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                Mat (Ident («namespace».Short (implode (lit "v94"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Other")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v109")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                                      Mat (Ident («namespace».Short (implode (lit "v38"))))
                                        [(Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Closnoinline")))))
                                              [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Clos")))))
                                              [Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                                                Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Int")))))
                                              [Pvar (implode (lit "v36"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Other")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Impossible")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Impossible")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))])])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "Clos")))))
                                  [Pvar (implode (lit "v55")), Pvar (implode (lit "v54")), Pvar (implode (lit "v53")),
                                    Pvar (implode (lit "v52"))],
                                Mat (Ident («namespace».Short (implode (lit "v94"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Other")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v109")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                                      Mat (Ident («namespace».Short (implode (lit "v51"))))
                                        [(Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Closnoinline")))))
                                              [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Clos")))))
                                              [Pvar (implode (lit "v46")), Pvar (implode (lit "v45")),
                                                Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Int")))))
                                              [Pvar (implode (lit "v49"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Other")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Impossible")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Impossible")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))])])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "Tuple")))))
                                  [Pvar (implode (lit "v70")), Pvar (implode (lit "v69"))],
                                Mat (Ident («namespace».Short (implode (lit "v94"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Other")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v109")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v68")), Pvar (implode (lit "v67"))],
                                      Mat (Ident («namespace».Short (implode (lit "v68"))))
                                        [(Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Closnoinline")))))
                                              [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Clos")))))
                                              [Pvar (implode (lit "v61")), Pvar (implode (lit "v60")),
                                                Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Int")))))
                                              [Pvar (implode (lit "v66"))],
                                            Mat (Ident («namespace».Short (implode (lit "v67"))))
                                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                  ast.If
                                                    (Log Andalso
                                                      (ast.App (Test (Compare Leq) IntT)
                                                        [Lit (IntLit (int_of_num 0)),
                                                          Ident («namespace».Short (implode (lit "v66")))])
                                                      (ast.App (Test (Compare Lt) IntT)
                                                        [Ident («namespace».Short (implode (lit "v66"))),
                                                          ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "length")))),
                                                              Ident («namespace».Short (implode (lit "v69")))]]))
                                                    (Con none
                                                      [ast.App Opapp
                                                          [ast.App Opapp
                                                              [Ident («namespace».Short (implode (lit "list_el"))),
                                                                ast.Let (some (implode (lit "k")))
                                                                  (Ident («namespace».Short (implode (lit "v66"))))
                                                                  (ast.If
                                                                    (ast.App (Test (Compare Lt) IntT)
                                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                                        Lit (IntLit (int_of_num 0))])
                                                                    (ast.App (Arith ast.Sub IntT)
                                                                      [Lit (IntLit (int_of_num 0)),
                                                                        Ident («namespace».Short (implode (lit "k")))])
                                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                                            Ident («namespace».Short (implode (lit "v69")))],
                                                        Ident («namespace».Short (implode (lit "v109")))])
                                                    (Con none
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "Other")))))
                                                          [],
                                                        Ident («namespace».Short (implode (lit "v109")))])),
                                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                                    [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                  Con none
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short (implode (lit "Other")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v109")))])]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Other")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Impossible")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Impossible")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))])])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "Int")))))
                                  [Pvar (implode (lit "v82"))],
                                Mat (Ident («namespace».Short (implode (lit "v94"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Other")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v109")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                                      Mat (Ident («namespace».Short (implode (lit "v81"))))
                                        [(Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Closnoinline")))))
                                              [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Clos")))))
                                              [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")),
                                                Pvar (implode (lit "v74")), Pvar (implode (lit "v73"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Int")))))
                                              [Pvar (implode (lit "v79"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Other")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Impossible")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Impossible")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))])])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "Other")))))
                                  [],
                                Mat (Ident («namespace».Short (implode (lit "v94"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con none
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Other")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v109")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
                                      Mat (Ident («namespace».Short (implode (lit "v93"))))
                                        [(Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Closnoinline")))))
                                              [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Clos")))))
                                              [Pvar (implode (lit "v88")), Pvar (implode (lit "v87")),
                                                Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Tuple")))))
                                              [Pvar (implode (lit "v90")), Pvar (implode (lit "v89"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Int")))))
                                              [Pvar (implode (lit "v91"))],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Other")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Other")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Impossible")))))
                                              [],
                                            Con none
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short (implode (lit "Impossible")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v109")))])])]),
                              (Pcon
                                  (some
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "Impossible")))))
                                  [],
                                Con none
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Impossible")))))
                                      [],
                                    Ident («namespace».Short (implode (lit "v109")))])])]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Length")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Lengthbyte")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refbyte")))))
                      [Pvar (implode (lit "v96"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Refarray")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Scanbyte")))))
                      [Pvar (implode (lit "v97"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Derefbyte")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Updatebyte")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Derefbit")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Updatebit")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Concatbytevec")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Copyword")))))
                      [Pvar (implode (lit "v98"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Copybyte")))))
                      [Pvar (implode (lit "v99"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Fromlistbyte")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Tolistbyte")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Lengthbytevec")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Derefbytevec")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Stringcmp")))))
                      [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xorbyte")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Boundscheckarray")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Boundscheckbit")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Boundscheckbyte")))))
                      [Pvar (implode (lit "v102"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mutcons")))))
                      [Pvar (implode (lit "v104")), Pvar (implode (lit "v103"))],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Updatecons")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Finalisecons")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))]),
                  (Pcon
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Configgc")))))
                      [],
                    Con none
                      [Con
                          (some
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "Other")))))
                          [],
                        Ident («namespace».Short (implode (lit "v109")))])]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install")))))
                [],
              Con none
                [Con
                    (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                    [],
                  Ident («namespace».Short (implode (lit "v109")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
                [Pvar (implode (lit "v106"))],
              Con none
                [Con
                    (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                    [],
                  Ident («namespace».Short (implode (lit "v109")))])])))

/- HOL4: from_closProg_env_37 = write «clos_known_known_op» clos_known_known_op_v from_closProg_env_36 -/
def from_closProg_env_37 : sem_env v :=
  write (implode (lit "clos_known_known_op")) clos_known_known_op_v from_closProg_env_36

/- HOL4: db_vars_vars_to_list_v =
  Closure (merge_env from_closProg_env_37 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (App Opapp
       [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
        App Opapp
          [Var (Short «toalist»); App Opapp [Var (Long «from_bvlProg» (Short «db_vars_db_to_set»)); Var (Short «v1»)]]]) -/
def db_vars_vars_to_list_v : v :=
  Closure (merge_env from_closProg_env_37 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [ast.App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
            Ident («namespace».Short (implode (lit "fst")))],
        ast.App Opapp
          [Ident («namespace».Short (implode (lit "toalist"))),
            ast.App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_bvlProg"))
                    («namespace».Short (implode (lit "db_vars_db_to_set")))),
                Ident («namespace».Short (implode (lit "v1")))]]])

/- HOL4: from_closProg_env_38 = write «db_vars_vars_to_list» db_vars_vars_to_list_v from_closProg_env_37 -/
def from_closProg_env_38 : sem_env v :=
  write (implode (lit "db_vars_vars_to_list")) db_vars_vars_to_list_v from_closProg_env_37

/- HOL4: db_vars_list_mk_union_v =
  Recclosure (merge_env from_closProg_env_38 (merge_env from_bvlProg_env_167 init_env))
    [(«db_vars_list_mk_union»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Long «from_bvlProg» (Short «Empty»))) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v2»)];
             App Opapp [Var (Short «db_vars_list_mk_union»); Var (Short «v1»)]])])] «db_vars_list_mk_union» -/
def db_vars_list_mk_union_v : v :=
  Recclosure (merge_env from_closProg_env_38 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "db_vars_list_mk_union"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Empty")))))
                []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              ast.App Opapp
                [ast.App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_bvlProg"))
                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  ast.App Opapp
                    [Ident («namespace».Short (implode (lit "db_vars_list_mk_union"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "db_vars_list_mk_union"))

/- HOL4: from_closProg_env_39 = write «db_vars_list_mk_union» db_vars_list_mk_union_v from_closProg_env_38 -/
def from_closProg_env_39 : sem_env v :=
  write (implode (lit "db_vars_list_mk_union")) db_vars_list_mk_union_v from_closProg_env_38

/- HOL4: clos_known_free_v =
  Recclosure (merge_env from_closProg_env_39 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_known_free»,«v104»,
      Mat (Var (Short «v104»))
        [(Pcon (SOME (Short «[]»)) [],
          Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Long «from_bvlProg» (Short «Empty»))) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v103»; Pvar «v102»],
          Mat (Var (Short «v102»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v103»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                  Con NONE
                    [Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Var_3»))) [Var (Short «v2»); Var (Short «v1»)];
                        Con (SOME (Short «[]»)) []];
                     Con (SOME (Long «from_bvlProg» (Short «Var_1»))) [Var (Short «v1»)]]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»; Pvar «v12»],
                  Let (SOME «v11»)
                    (App Opapp
                       [Var (Short «clos_known_free»);
                        Con (SOME (Short «::»)) [Var (Short «v14»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v11»))
                       [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                         Let (SOME «v8»)
                           (App Opapp
                              [Var (Short «clos_known_free»);
                               Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v8»))
                              [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                Let (SOME «v5»)
                                  (App Opapp
                                     [Var (Short «clos_known_free»);
                                      Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]])
                                  (Mat (Var (Short «v5»))
                                     [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                       Con NONE
                                         [Con (SOME (Short «::»))
                                            [Con (SOME (Long «explorerProg» (Short «If_4»)))
                                               [Var (Short «v15»);
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v10»)];
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v7»)];
                                                App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v4»)]];
                                             Con (SOME (Short «[]»)) []];
                                          App Opapp
                                            [App Opapp
                                               [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v9»)];
                                             App Opapp
                                               [App Opapp
                                                  [Var (Long «from_bvlProg» (Short «db_vars_mk_union»));
                                                   Var (Short «v6»)]; Var (Short «v3»)]]])]))]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
                  Let (SOME «v21») (App Opapp [Var (Short «clos_known_free»); Var (Short «v23»)])
                    (Mat (Var (Short «v21»))
                       [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                         Let (SOME «v18»)
                           (App Opapp
                              [Var (Short «clos_known_free»);
                               Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v18»))
                              [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Let_3»)))
                                        [Var (Short «v24»); Var (Short «v20»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v17»)]];
                                      Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v19»)];
                                      Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                        [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v23»)];
                                         Var (Short «v16»)]]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v29»; Pvar «v28»],
                  Let (SOME «v27»)
                    (App Opapp
                       [Var (Short «clos_known_free»);
                        Con (SOME (Short «::»)) [Var (Short «v28»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v27»))
                       [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Raise_4»)))
                                 [Var (Short «v29»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v26»)]];
                               Con (SOME (Short «[]»)) []]; Var (Short «v25»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
                  Let (SOME «v35»)
                    (App Opapp
                       [Var (Short «clos_known_free»);
                        Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v35»))
                       [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                         Let (SOME «v32»)
                           (App Opapp
                              [Var (Short «clos_known_free»);
                               Con (SOME (Short «::»)) [Var (Short «v36»); Con (SOME (Short «[]»)) []]])
                           (Mat (Var (Short «v32»))
                              [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «Handle_2»)))
                                        [Var (Short «v38»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v34»)];
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v31»)]];
                                      Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v33»)];
                                      Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                        [Lit (IntLit 1); Var (Short «v30»)]]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v43»; Pvar «v42»],
                  Let (SOME «v41»)
                    (App Opapp
                       [Var (Short «clos_known_free»);
                        Con (SOME (Short «::»)) [Var (Short «v42»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v41»))
                       [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                                 [Var (Short «v43»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v40»)]];
                               Con (SOME (Short «[]»)) []]; Var (Short «v39»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v50»; Pvar «v49»; Pvar «v48»; Pvar «v47»],
                  Let (SOME «v46») (App Opapp [Var (Short «clos_known_free»); Var (Short «v47»)])
                    (Mat (Var (Short «v46»))
                       [(Pcon NONE [Pvar «v45»; Pvar «v44»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Call_4»)))
                                 [Var (Short «v50»); Var (Short «v49»); Var (Short «v48»); Var (Short «v45»)];
                               Con (SOME (Short «[]»)) []]; Var (Short «v44»)])]));
                 (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v60»; Pvar «v59»; Pvar «v58»; Pvar «v57»],
                  Let (SOME «v56»)
                    (App Opapp
                       [Var (Short «clos_known_free»);
                        Con (SOME (Short «::»)) [Var (Short «v58»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v56»))
                       [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                         Let (SOME «v53») (App Opapp [Var (Short «clos_known_free»); Var (Short «v57»)])
                           (Mat (Var (Short «v53»))
                              [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                Con NONE
                                  [Con (SOME (Short «::»))
                                     [Con (SOME (Long «explorerProg» (Short «App_1»)))
                                        [Var (Short «v60»); Var (Short «v59»);
                                         App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v55»)];
                                         Var (Short «v52»)]; Con (SOME (Short «[]»)) []];
                                   App Opapp
                                     [App Opapp
                                        [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v54»)];
                                      Var (Short «v51»)]])]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                    [Pvar «v69»; Pvar «v68»; Pvar «v67»; Pvar «v66»; Pvar «v65»],
                  Let (SOME «v64»)
                    (App Opapp
                       [Var (Short «clos_known_free»);
                        Con (SOME (Short «::»)) [Var (Short «v65»); Con (SOME (Short «[]»)) []]])
                    (Mat (Var (Short «v64»))
                       [(Pcon NONE [Pvar «v63»; Pvar «v62»],
                         Let (SOME «v61»)
                           (Con (SOME (Long «from_bvlProg» (Short «Shift_2»))) [Var (Short «v66»); Var (Short «v62»)])
                           (Con NONE
                              [Con (SOME (Short «::»))
                                 [Con (SOME (Long «explorerProg» (Short «Fn»)))
                                    [Var (Short «v69»); Var (Short «v68»);
                                     Con (SOME (Short «Some»))
                                       [App Opapp [Var (Short «db_vars_vars_to_list»); Var (Short «v61»)]];
                                     Var (Short «v66»); App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v63»)]];
                                  Con (SOME (Short «[]»)) []]; Var (Short «v61»)]))]));
                 (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                    [Pvar «v87»; Pvar «v86»; Pvar «v85»; Pvar «v84»; Pvar «v83»],
                  Let (SOME «v82») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v84»)])
                    (Let (SOME «v75»)
                       (App Opapp
                          [App Opapp
                             [Var (Long «List» (Short «map»));
                              Fun «v81»
                                (Mat (Var (Short «v81»))
                                   [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                                     Let (SOME «v78»)
                                       (App Opapp
                                          [Var (Short «clos_known_free»);
                                           Con (SOME (Short «::»)) [Var (Short «v79»); Con (SOME (Short «[]»)) []]])
                                       (Mat (Var (Short «v78»))
                                          [(Pcon NONE [Pvar «v77»; Pvar «v76»],
                                            Con NONE
                                              [Con NONE
                                                 [Var (Short «v80»);
                                                  App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v77»)]];
                                               Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                                 [App (Arith Add IntT) [Var (Short «v80»); Var (Short «v82»)];
                                                  Var (Short «v76»)]])]))])]; Var (Short «v84»)])
                       (Let (SOME «v74»)
                          (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v75»)])
                          (Let (SOME «v73»)
                             (App Opapp
                                [Var (Short «db_vars_list_mk_union»);
                                 App Opapp
                                   [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v75»)]])
                             (Let (SOME «v72»)
                                (App Opapp
                                   [Var (Short «clos_known_free»);
                                    Con (SOME (Short «::»)) [Var (Short «v83»); Con (SOME (Short «[]»)) []]])
                                (Mat (Var (Short «v72»))
                                   [(Pcon NONE [Pvar «v71»; Pvar «v70»],
                                     Con NONE
                                       [Con (SOME (Short «::»))
                                          [Con (SOME (Long «explorerProg» (Short «Letrec_1»)))
                                             [Var (Short «v87»); Var (Short «v86»);
                                              Con (SOME (Short «Some»))
                                                [App Opapp [Var (Short «db_vars_vars_to_list»); Var (Short «v73»)]];
                                              Var (Short «v74»);
                                              App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v71»)]];
                                           Con (SOME (Short «[]»)) []];
                                        App Opapp
                                          [App Opapp
                                             [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v73»)];
                                           Con (SOME (Long «from_bvlProg» (Short «Shift_2»)))
                                             [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v84»)];
                                              Var (Short «v70»)]]])]))))));
                 (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v93»; Pvar «v92»; Pvar «v91»],
                  Let (SOME «v90») (App Opapp [Var (Short «clos_known_free»); Var (Short «v91»)])
                    (Mat (Var (Short «v90»))
                       [(Pcon NONE [Pvar «v89»; Pvar «v88»],
                         Con NONE
                           [Con (SOME (Short «::»))
                              [Con (SOME (Long «explorerProg» (Short «Op_2»)))
                                 [Var (Short «v93»); Var (Short «v92»); Var (Short «v89»)]; Con (SOME (Short «[]»)) []];
                            Var (Short «v88»)])]))]);
             (Pcon (SOME (Short «::»)) [Pvar «v101»; Pvar «v100»],
              Let (SOME «v99»)
                (App Opapp
                   [Var (Short «clos_known_free»);
                    Con (SOME (Short «::»)) [Var (Short «v103»); Con (SOME (Short «[]»)) []]])
                (Mat (Var (Short «v99»))
                   [(Pcon NONE [Pvar «v98»; Pvar «v97»],
                     Let (SOME «v96»)
                       (App Opapp
                          [Var (Short «clos_known_free»);
                           Con (SOME (Short «::»)) [Var (Short «v101»); Var (Short «v100»)]])
                       (Mat (Var (Short «v96»))
                          [(Pcon NONE [Pvar «v95»; Pvar «v94»],
                            Con NONE
                              [App ListAppend [Var (Short «v98»); Var (Short «v95»)];
                               App Opapp
                                 [App Opapp [Var (Long «from_bvlProg» (Short «db_vars_mk_union»)); Var (Short «v97»)];
                                  Var (Short «v94»)]])]))]))])])] «clos_known_free» -/
def clos_known_free_v : v :=
  Recclosure (merge_env from_closProg_env_39 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_known_free"), implode (lit "v104"),
        Mat (Ident («namespace».Short (implode (lit "v104"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con none
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con
                    (some («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "Empty")))))
                    []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
              Mat (Ident («namespace».Short (implode (lit "v102"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v103"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_3")))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_bvlProg"))
                                    («namespace».Short (implode (lit "Var_1")))))
                                [Ident («namespace».Short (implode (lit "v1")))]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_4")))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13")),
                              Pvar (implode (lit "v12"))],
                          ast.Let (some (implode (lit "v11")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v14"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v11"))))
                              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                  ast.Let (some (implode (lit "v8")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v13"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                          ast.Let (some (implode (lit "v5")))
                                            (ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v12"))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                                            (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "::"))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "If_4")))))
                                                            [Ident («namespace».Short (implode (lit "v15"))),
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v10")))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v7")))],
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v4")))]],
                                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                                      ast.App Opapp
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_bvlProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "db_vars_mk_union")))),
                                                              Ident («namespace».Short (implode (lit "v9")))],
                                                          ast.App Opapp
                                                            [ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_bvlProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "db_vars_mk_union")))),
                                                                  Ident («namespace».Short (implode (lit "v6")))],
                                                              Ident
                                                                («namespace».Short (implode (lit "v3")))]]])]))]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                          ast.Let (some (implode (lit "v21")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Ident («namespace».Short (implode (lit "v23")))])
                            (Mat (Ident («namespace».Short (implode (lit "v21"))))
                              [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                  ast.Let (some (implode (lit "v18")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v22"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                      [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Let_3")))))
                                                    [Ident («namespace».Short (implode (lit "v24"))),
                                                      Ident («namespace».Short (implode (lit "v20"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v17")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v19")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v23")))],
                                                      Ident («namespace».Short (implode (lit "v16")))]]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_4")))))
                            [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                          ast.Let (some (implode (lit "v27")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v28"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v27"))))
                              [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Raise_4")))))
                                            [Ident («namespace».Short (implode (lit "v29"))),
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v26")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v25")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_2")))))
                            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                          ast.Let (some (implode (lit "v35")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v37"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v35"))))
                              [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                  ast.Let (some (implode (lit "v32")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v36"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v32"))))
                                      [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Handle_2")))))
                                                    [Ident («namespace».Short (implode (lit "v38"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v34")))],
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v31")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v33")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [Lit (IntLit (int_of_num 1)),
                                                      Ident («namespace».Short (implode (lit "v30")))]]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_4")))))
                            [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                          ast.Let (some (implode (lit "v41")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v42"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v41"))))
                              [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Tick_4")))))
                                            [Ident («namespace».Short (implode (lit "v43"))),
                                              ast.App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "hd")))),
                                                  Ident («namespace».Short (implode (lit "v40")))]],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v39")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_4")))))
                            [Pvar (implode (lit "v50")), Pvar (implode (lit "v49")), Pvar (implode (lit "v48")),
                              Pvar (implode (lit "v47"))],
                          ast.Let (some (implode (lit "v46")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Ident («namespace».Short (implode (lit "v47")))])
                            (Mat (Ident («namespace».Short (implode (lit "v46"))))
                              [(Pcon none [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Call_4")))))
                                            [Ident («namespace».Short (implode (lit "v50"))),
                                              Ident («namespace».Short (implode (lit "v49"))),
                                              Ident («namespace».Short (implode (lit "v48"))),
                                              Ident («namespace».Short (implode (lit "v45")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v44")))])])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Pvar (implode (lit "v60")), Pvar (implode (lit "v59")), Pvar (implode (lit "v58")),
                              Pvar (implode (lit "v57"))],
                          ast.Let (some (implode (lit "v56")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v58"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v56"))))
                              [(Pcon none [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                  ast.Let (some (implode (lit "v53")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                        Ident («namespace».Short (implode (lit "v57")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v53"))))
                                      [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "App_1")))))
                                                    [Ident («namespace».Short (implode (lit "v60"))),
                                                      Ident («namespace».Short (implode (lit "v59"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v55")))],
                                                      Ident («namespace».Short (implode (lit "v52")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v54")))],
                                                  Ident («namespace».Short (implode (lit "v51")))]])]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fn")))))
                            [Pvar (implode (lit "v69")), Pvar (implode (lit "v68")), Pvar (implode (lit "v67")),
                              Pvar (implode (lit "v66")), Pvar (implode (lit "v65"))],
                          ast.Let (some (implode (lit "v64")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v65"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat (Ident («namespace».Short (implode (lit "v64"))))
                              [(Pcon none [Pvar (implode (lit "v63")), Pvar (implode (lit "v62"))],
                                  ast.Let (some (implode (lit "v61")))
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "from_bvlProg"))
                                          («namespace».Short (implode (lit "Shift_2")))))
                                      [Ident («namespace».Short (implode (lit "v66"))),
                                        Ident («namespace».Short (implode (lit "v62")))])
                                    (Con none
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Fn")))))
                                              [Ident («namespace».Short (implode (lit "v69"))),
                                                Ident («namespace».Short (implode (lit "v68"))),
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [ast.App Opapp
                                                      [Ident («namespace».Short (implode (lit "db_vars_vars_to_list"))),
                                                        Ident («namespace».Short (implode (lit "v61")))]],
                                                Ident («namespace».Short (implode (lit "v66"))),
                                                ast.App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "hd")))),
                                                    Ident («namespace».Short (implode (lit "v63")))]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []],
                                        Ident («namespace».Short (implode (lit "v61")))]))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letrec_1")))))
                            [Pvar (implode (lit "v87")), Pvar (implode (lit "v86")), Pvar (implode (lit "v85")),
                              Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                          ast.Let (some (implode (lit "v82")))
                            (ast.App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v84")))])
                            (ast.Let (some (implode (lit "v75")))
                              (ast.App Opapp
                                [ast.App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v81"))
                                        (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                          [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                              ast.Let (some (implode (lit "v78")))
                                                (ast.App Opapp
                                                  [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v79"))),
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                (Mat (Ident («namespace».Short (implode (lit "v78"))))
                                                  [(Pcon none [Pvar (implode (lit "v77")), Pvar (implode (lit "v76"))],
                                                      Con none
                                                        [Con none
                                                            [Ident («namespace».Short (implode (lit "v80"))),
                                                              ast.App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "hd")))),
                                                                  Ident («namespace».Short (implode (lit "v77")))]],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_bvlProg"))
                                                                («namespace».Short (implode (lit "Shift_2")))))
                                                            [ast.App (Arith ast.Add IntT)
                                                                [Ident («namespace».Short (implode (lit "v80"))),
                                                                  Ident («namespace».Short (implode (lit "v82")))],
                                                              Ident («namespace».Short (implode (lit "v76")))]])]))])],
                                  Ident («namespace».Short (implode (lit "v84")))])
                              (ast.Let (some (implode (lit "v74")))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident («namespace».Short (implode (lit "fst")))],
                                    Ident («namespace».Short (implode (lit "v75")))])
                                (ast.Let (some (implode (lit "v73")))
                                  (ast.App Opapp
                                    [Ident («namespace».Short (implode (lit "db_vars_list_mk_union"))),
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "snd")))],
                                          Ident («namespace».Short (implode (lit "v75")))]])
                                  (ast.Let (some (implode (lit "v72")))
                                    (ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v83"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                    (Mat (Ident («namespace».Short (implode (lit "v72"))))
                                      [(Pcon none [Pvar (implode (lit "v71")), Pvar (implode (lit "v70"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Letrec_1")))))
                                                    [Ident («namespace».Short (implode (lit "v87"))),
                                                      Ident («namespace».Short (implode (lit "v86"))),
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [ast.App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "db_vars_vars_to_list"))),
                                                              Ident («namespace».Short (implode (lit "v73")))]],
                                                      Ident («namespace».Short (implode (lit "v74"))),
                                                      ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "hd")))),
                                                          Ident («namespace».Short (implode (lit "v71")))]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                                              ast.App Opapp
                                                [ast.App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_bvlProg"))
                                                          («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                      Ident («namespace».Short (implode (lit "v73")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_bvlProg"))
                                                        («namespace».Short (implode (lit "Shift_2")))))
                                                    [ast.App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v84")))],
                                                      Ident («namespace».Short (implode (lit "v70")))]]])])))))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Pvar (implode (lit "v93")), Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                          ast.Let (some (implode (lit "v90")))
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                Ident («namespace».Short (implode (lit "v91")))])
                            (Mat (Ident («namespace».Short (implode (lit "v90"))))
                              [(Pcon none [Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                                  Con none
                                    [Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Op_2")))))
                                            [Ident («namespace».Short (implode (lit "v93"))),
                                              Ident («namespace».Short (implode (lit "v92"))),
                                              Ident («namespace».Short (implode (lit "v89")))],
                                          Con (some («namespace».Short (implode (lit "[]")))) []],
                                      Ident («namespace».Short (implode (lit "v88")))])]))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                    ast.Let (some (implode (lit "v99")))
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_known_free"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v103"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (Mat (Ident («namespace».Short (implode (lit "v99"))))
                        [(Pcon none [Pvar (implode (lit "v98")), Pvar (implode (lit "v97"))],
                            ast.Let (some (implode (lit "v96")))
                              (ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_known_free"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v101"))),
                                      Ident («namespace».Short (implode (lit "v100")))]])
                              (Mat (Ident («namespace».Short (implode (lit "v96"))))
                                [(Pcon none [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                                    Con none
                                      [ast.App ListAppend
                                          [Ident («namespace».Short (implode (lit "v98"))),
                                            Ident («namespace».Short (implode (lit "v95")))],
                                        ast.App Opapp
                                          [ast.App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "from_bvlProg"))
                                                    («namespace».Short (implode (lit "db_vars_mk_union")))),
                                                Ident («namespace».Short (implode (lit "v97")))],
                                            Ident («namespace».Short (implode (lit "v94")))]])]))]))])])]
    (implode (lit "clos_known_free"))

/- HOL4: from_closProg_env_40 = write «clos_known_free» clos_known_free_v from_closProg_env_39 -/
def from_closProg_env_40 : sem_env v :=
  write (implode (lit "clos_known_free")) clos_known_free_v from_closProg_env_39

/- HOL4: clos_known_get_size_sc_aux_v =
  Recclosure (merge_env from_closProg_env_40 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_known_get_size_sc_aux»,«v58»,
      Fun «v59»
        (Mat (Var (Short «v59»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v58»));
            (Pcon (SOME (Short «::»)) [Pvar «v57»; Pvar «v56»],
             Mat (Var (Short «v56»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v57»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»))));
                    (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»],
                     Let (SOME «v5»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v4»)
                             (App Opapp
                                [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v5»)];
                                 Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]])
                             (If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (Let (SOME «v3»)
                                   (App Opapp
                                      [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v4»)];
                                       Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]])
                                   (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                      (App Opapp
                                         [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v3»)];
                                          Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]])))))));
                    (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                     Let (SOME «v11»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v10»)
                             (App Opapp
                                [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v11»)];
                                 Var (Short «v13»)])
                             (If (App (Test Equal IntT) [Var (Short «v10»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (App Opapp
                                   [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v10»)];
                                    Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]])))));
                    (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v17»; Pvar «v16»],
                     Let (SOME «v15»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v15»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (App Opapp
                             [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v15»)];
                              Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]])));
                    (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],
                     Let (SOME «v19»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v19»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v18»)
                             (App Opapp
                                [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v19»)];
                                 Con (SOME (Short «::»)) [Var (Short «v21»); Con (SOME (Short «[]»)) []]])
                             (If (App (Test Equal IntT) [Var (Short «v18»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (App Opapp
                                   [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v18»)];
                                    Con (SOME (Short «::»)) [Var (Short «v20»); Con (SOME (Short «[]»)) []]])))));
                    (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v24»; Pvar «v23»],
                     App Opapp
                       [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v58»)];
                        Con (SOME (Short «::»)) [Var (Short «v23»); Con (SOME (Short «[]»)) []]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
                     Let (SOME «v25»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v25»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (App Opapp
                             [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v25»)];
                              Var (Short «v26»)])));
                    (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
                     Let (SOME «v31»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v31»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v30»)
                             (App Opapp
                                [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v31»)];
                                 Con (SOME (Short «::»)) [Var (Short «v33»); Con (SOME (Short «[]»)) []]])
                             (If (App (Test Equal IntT) [Var (Short «v30»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (App Opapp
                                   [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v30»)];
                                    Var (Short «v32»)])))));
                    (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                       [Pvar «v41»; Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»],
                     Let (SOME «v36»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v36»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (App Opapp
                             [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v36»)];
                              Con (SOME (Short «::»)) [Var (Short «v37»); Con (SOME (Short «[]»)) []]])));
                    (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                       [Pvar «v48»; Pvar «v47»; Pvar «v46»; Pvar «v45»; Pvar «v44»],
                     Let (SOME «v43»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v43»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Let (SOME «v42»)
                             (App Opapp
                                [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v43»)];
                                 App Opapp
                                   [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v45»)]])
                             (If (App (Test Equal IntT) [Var (Short «v42»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                (App Opapp
                                   [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v42»)];
                                    Con (SOME (Short «::»)) [Var (Short «v44»); Con (SOME (Short «[]»)) []]])))));
                    (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v52»; Pvar «v51»; Pvar «v50»],
                     Let (SOME «v49»)
                       (Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v58»); Lit (IntLit 1)])
                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                             (Var (Short «k»))))
                       (If (App (Test Equal IntT) [Var (Short «v49»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (App Opapp
                             [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v49»)];
                              Var (Short «v50»)])))]);
                (Pcon (SOME (Short «::»)) [Pvar «v55»; Pvar «v54»],
                 If (App (Test Equal IntT) [Var (Short «v58»); Lit (IntLit 0)]) (Var (Short «v58»))
                   (Let (SOME «v53»)
                      (App Opapp
                         [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v58»)];
                          Con (SOME (Short «::»)) [Var (Short «v57»); Con (SOME (Short «[]»)) []]])
                      (If (App (Test Equal IntT) [Var (Short «v53»); Lit (IntLit 0)]) (Var (Short «v53»))
                         (App Opapp
                            [App Opapp [Var (Short «clos_known_get_size_sc_aux»); Var (Short «v53»)];
                             Con (SOME (Short «::»)) [Var (Short «v55»); Var (Short «v54»)]]))))])]))]
    «clos_known_get_size_sc_aux» -/
def clos_known_get_size_sc_aux_v : v :=
  Recclosure (merge_env from_closProg_env_40 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_known_get_size_sc_aux"), implode (lit "v58"),
        Fun (implode (lit "v59"))
          (Mat (Ident («namespace».Short (implode (lit "v59"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v58")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                Mat (Ident («namespace».Short (implode (lit "v56"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v57"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Var_3")))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            ast.Let (some (implode (lit "k")))
                              (ast.App (Arith ast.Sub IntT)
                                [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                              (ast.If
                                (ast.App (Test (Compare Lt) IntT)
                                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "If_4")))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                                Pvar (implode (lit "v6"))],
                            ast.Let (some (implode (lit "v5")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.Let (some (implode (lit "v4")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v8"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (ast.If
                                    (ast.App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (ast.Let (some (implode (lit "v3")))
                                      (ast.App Opapp
                                        [ast.App Opapp
                                            [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                              Ident («namespace».Short (implode (lit "v4")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                                      (ast.If
                                        (ast.App (Test ast.Equal IntT)
                                          [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0)))
                                        (ast.App Opapp
                                          [ast.App Opapp
                                              [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                                Ident («namespace».Short (implode (lit "v3")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]))))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Let_3")))))
                              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            ast.Let (some (implode (lit "v11")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.Let (some (implode (lit "v10")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                          Ident («namespace».Short (implode (lit "v11")))],
                                      Ident («namespace».Short (implode (lit "v13")))])
                                  (ast.If
                                    (ast.App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v10"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Raise_4")))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            ast.Let (some (implode (lit "v15")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v15"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v16"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Handle_2")))))
                              [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                            ast.Let (some (implode (lit "v19")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v19"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.Let (some (implode (lit "v18")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                          Ident («namespace».Short (implode (lit "v19")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v21"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (ast.If
                                    (ast.App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v18"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                            Ident («namespace».Short (implode (lit "v18")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v20"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Tick_4")))))
                              [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                    Ident («namespace».Short (implode (lit "v58")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v23"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Call_4")))))
                              [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                                Pvar (implode (lit "v26"))],
                            ast.Let (some (implode (lit "v25")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v25"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                        Ident («namespace».Short (implode (lit "v25")))],
                                    Ident («namespace».Short (implode (lit "v26")))]))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App_1")))))
                              [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                                Pvar (implode (lit "v32"))],
                            ast.Let (some (implode (lit "v31")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v31"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.Let (some (implode (lit "v30")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                          Ident («namespace».Short (implode (lit "v31")))],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v33"))),
                                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                                  (ast.If
                                    (ast.App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v30"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                            Ident («namespace».Short (implode (lit "v30")))],
                                        Ident («namespace».Short (implode (lit "v32")))]))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Fn")))))
                              [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39")),
                                Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
                            ast.Let (some (implode (lit "v36")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v36"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                        Ident («namespace».Short (implode (lit "v36")))],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Ident («namespace».Short (implode (lit "v37"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Letrec_1")))))
                              [Pvar (implode (lit "v48")), Pvar (implode (lit "v47")), Pvar (implode (lit "v46")),
                                Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                            ast.Let (some (implode (lit "v43")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v43"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.Let (some (implode (lit "v42")))
                                  (ast.App Opapp
                                    [ast.App Opapp
                                        [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                          Ident («namespace».Short (implode (lit "v43")))],
                                      ast.App Opapp
                                        [ast.App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Ident («namespace».Short (implode (lit "snd")))],
                                          Ident («namespace».Short (implode (lit "v45")))]])
                                  (ast.If
                                    (ast.App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v42"))), Lit (IntLit (int_of_num 0))])
                                    (Lit (IntLit (int_of_num 0)))
                                    (ast.App Opapp
                                      [ast.App Opapp
                                          [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                            Ident («namespace».Short (implode (lit "v42")))],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v44"))),
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]))))),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Op_2")))))
                              [Pvar (implode (lit "v52")), Pvar (implode (lit "v51")), Pvar (implode (lit "v50"))],
                            ast.Let (some (implode (lit "v49")))
                              (ast.Let (some (implode (lit "k")))
                                (ast.App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 1))])
                                (ast.If
                                  (ast.App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                              (ast.If
                                (ast.App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v49"))), Lit (IntLit (int_of_num 0))])
                                (Lit (IntLit (int_of_num 0)))
                                (ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                        Ident («namespace».Short (implode (lit "v49")))],
                                    Ident («namespace».Short (implode (lit "v50")))])))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                      ast.If
                        (ast.App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v58"))), Lit (IntLit (int_of_num 0))])
                        (Ident («namespace».Short (implode (lit "v58"))))
                        (ast.Let (some (implode (lit "v53")))
                          (ast.App Opapp
                            [ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v57"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]])
                          (ast.If
                            (ast.App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v53"))), Lit (IntLit (int_of_num 0))])
                            (Ident («namespace».Short (implode (lit "v53"))))
                            (ast.App Opapp
                              [ast.App Opapp
                                  [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                                    Ident («namespace».Short (implode (lit "v53")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v55"))),
                                    Ident («namespace».Short (implode (lit "v54")))]]))))])]))]
    (implode (lit "clos_known_get_size_sc_aux"))

/- HOL4: from_closProg_env_41 = write «clos_known_get_size_sc_aux» clos_known_get_size_sc_aux_v from_closProg_env_40 -/
def from_closProg_env_41 : sem_env v :=
  write (implode (lit "clos_known_get_size_sc_aux")) clos_known_get_size_sc_aux_v from_closProg_env_40

/- HOL4: clos_known_get_size_sc_v =
  Closure (merge_env from_closProg_env_41 (merge_env from_bvlProg_env_167 init_env)) «v3»
    (Fun «v2»
       (Let (SOME «v1»)
          (App Opapp
             [App Opapp
                [Var (Short «clos_known_get_size_sc_aux»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
              Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]])
          (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
             (Con (SOME (Short «Some»))
                [Let (SOME «k»)
                   (App (Arith Sub IntT) [App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]; Var (Short «v1»)])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))])))) -/
def clos_known_get_size_sc_v : v :=
  Closure (merge_env from_closProg_env_41 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (ast.Let (some (implode (lit "v1")))
        (ast.App Opapp
          [ast.App Opapp
              [Ident («namespace».Short (implode (lit "clos_known_get_size_sc_aux"))),
                ast.App (Arith ast.Add IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
            Con (some («namespace».Short (implode (lit "::"))))
              [Ident («namespace».Short (implode (lit "v2"))), Con (some («namespace».Short (implode (lit "[]")))) []]])
        (ast.If
          (ast.App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
          (Con (some («namespace».Short (implode (lit "None")))) [])
          (Con (some («namespace».Short (implode (lit "Some"))))
            [ast.Let (some (implode (lit "k")))
                (ast.App (Arith ast.Sub IntT)
                  [ast.App (Arith ast.Add IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (ast.If
                  (ast.App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))]))))

/- HOL4: from_closProg_env_42 = write «clos_known_get_size_sc» clos_known_get_size_sc_v from_closProg_env_41 -/
def from_closProg_env_42 : sem_env v :=
  write (implode (lit "clos_known_get_size_sc")) clos_known_get_size_sc_v from_closProg_env_41

/- HOL4: from_closProg_env_43 =
  write_cons «Inld_letinline» (1,TypeStamp «Inld_letinline» 156 2)
    (write_cons «Inld_annotate» (1,TypeStamp «Inld_annotate» 156 1)
       (write_cons «Inld_nothing» (0,TypeStamp «Inld_nothing» 156 0) from_closProg_env_42)) -/
def from_closProg_env_43 : sem_env v :=
  write_cons (implode (lit "Inld_letinline")) (1, TypeStamp (implode (lit "Inld_letinline")) 156 2)
    (write_cons (implode (lit "Inld_annotate")) (1, TypeStamp (implode (lit "Inld_annotate")) 156 1)
      (write_cons (implode (lit "Inld_nothing")) (0, TypeStamp (implode (lit "Inld_nothing")) 156 0)
        from_closProg_env_42))

/- HOL4: from_closProg_env_44 =
  write_cons «Go_none» (0,TypeStamp «Go_none» 157 2)
    (write_cons «Go_nulltuple» (1,TypeStamp «Go_nulltuple» 157 1)
       (write_cons «Go_int» (1,TypeStamp «Go_int» 157 0) from_closProg_env_43)) -/
def from_closProg_env_44 : sem_env v :=
  write_cons (implode (lit "Go_none")) (0, TypeStamp (implode (lit "Go_none")) 157 2)
    (write_cons (implode (lit "Go_nulltuple")) (1, TypeStamp (implode (lit "Go_nulltuple")) 157 1)
      (write_cons (implode (lit "Go_int")) (1, TypeStamp (implode (lit "Go_int")) 157 0) from_closProg_env_43))

/- HOL4: clos_known_contains_closures_v =
  Recclosure (merge_env from_closProg_env_44 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_known_contains_closures»,«v42»,
      Mat (Var (Short «v42»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v41»; Pvar «v40»],
          Mat (Var (Short «v40»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v41»))
                [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
                  App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                  If
                    (App Opapp
                       [Var (Short «clos_known_contains_closures»);
                        Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                    (If
                       (App Opapp
                          [Var (Short «clos_known_contains_closures»);
                           Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]])
                       (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                       (App Opapp
                          [Var (Short «clos_known_contains_closures»);
                           Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]])));
                 (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v9»; Pvar «v8»; Pvar «v7»],
                  If (App Opapp [Var (Short «clos_known_contains_closures»); Var (Short «v8»)])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                    (App Opapp
                       [Var (Short «clos_known_contains_closures»);
                        Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]]));
                 (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v11»; Pvar «v10»],
                  App Opapp
                    [Var (Short «clos_known_contains_closures»);
                     Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                  If
                    (App Opapp
                       [Var (Short «clos_known_contains_closures»);
                        Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                    (App Opapp
                       [Var (Short «clos_known_contains_closures»);
                        Con (SOME (Short «::»)) [Var (Short «v12»); Con (SOME (Short «[]»)) []]]));
                 (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v16»; Pvar «v15»],
                  App Opapp
                    [Var (Short «clos_known_contains_closures»);
                     Con (SOME (Short «::»)) [Var (Short «v15»); Con (SOME (Short «[]»)) []]]);
                 (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»; Pvar «v17»],
                  App Opapp [Var (Short «clos_known_contains_closures»); Var (Short «v17»)]);
                 (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»; Pvar «v21»],
                  If
                    (App Opapp
                       [Var (Short «clos_known_contains_closures»);
                        Con (SOME (Short «::»)) [Var (Short «v22»); Con (SOME (Short «[]»)) []]])
                    (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                    (App Opapp [Var (Short «clos_known_contains_closures»); Var (Short «v21»)]));
                 (Pcon (SOME (Long «explorerProg» (Short «Fn»)))
                    [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
                    [Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»; Pvar «v30»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],
                  App Opapp [Var (Short «clos_known_contains_closures»); Var (Short «v35»)])]);
             (Pcon (SOME (Short «::»)) [Pvar «v39»; Pvar «v38»],
              If
                (App Opapp
                   [Var (Short «clos_known_contains_closures»);
                    Con (SOME (Short «::»)) [Var (Short «v41»); Con (SOME (Short «[]»)) []]])
                (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                (App Opapp
                   [Var (Short «clos_known_contains_closures»);
                    Con (SOME (Short «::»)) [Var (Short «v39»); Var (Short «v38»)]]))])])]
    «clos_known_contains_closures» -/
def clos_known_contains_closures_v : v :=
  Recclosure (merge_env from_closProg_env_44 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_known_contains_closures"), implode (lit "v42"),
        Mat (Ident («namespace».Short (implode (lit "v42"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
              Mat (Ident («namespace».Short (implode (lit "v40"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v41"))))
                      [(Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Var_3")))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "If_4")))))
                            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                              Pvar (implode (lit "v3"))],
                          ast.If
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (ast.App (Test (Compare Leq) IntT)
                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                            (ast.If
                              (ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]])
                              (ast.App (Test (Compare Leq) IntT)
                                [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (ast.App Opapp
                                [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]))),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let_3")))))
                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          ast.If
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Ident («namespace».Short (implode (lit "v8")))])
                            (ast.App (Test (Compare Leq) IntT)
                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v7"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Raise_4")))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v10"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Handle_2")))))
                            [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                          ast.If
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v13"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (ast.App (Test (Compare Leq) IntT)
                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v12"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Tick_4")))))
                            [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v15"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Call_4")))))
                            [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18")),
                              Pvar (implode (lit "v17"))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                              Ident («namespace».Short (implode (lit "v17")))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App_1")))))
                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22")),
                              Pvar (implode (lit "v21"))],
                          ast.If
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v22"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (ast.App (Test (Compare Leq) IntT)
                              [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                            (ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Ident («namespace».Short (implode (lit "v21")))])),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fn")))))
                            [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                              Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Letrec_1")))))
                            [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32")),
                              Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Op_2")))))
                            [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                          ast.App Opapp
                            [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                              Ident («namespace».Short (implode (lit "v35")))])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                    ast.If
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v41"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]])
                      (ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v39"))),
                              Ident («namespace».Short (implode (lit "v38")))]]))])])]
    (implode (lit "clos_known_contains_closures"))

/- HOL4: from_closProg_env_45 = write «clos_known_contains_closures» clos_known_contains_closures_v from_closProg_env_44 -/
def from_closProg_env_45 : sem_env v :=
  write (implode (lit "clos_known_contains_closures")) clos_known_contains_closures_v from_closProg_env_44

/- HOL4: clos_known_closed_v =
  Closure (merge_env from_closProg_env_45 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (App Equality
       [App Opapp
          [Var (Long «from_bvlProg» (Short «db_vars_db_to_set»));
           App Opapp
             [Var (Short «snd»);
              App Opapp
                [Var (Short «clos_known_free»); Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]]];
        Con (SOME (Short «Ln»)) []]) -/
def clos_known_closed_v : v :=
  Closure (merge_env from_closProg_env_45 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.App Equality
      [ast.App Opapp
          [Ident
              («namespace».Long (implode (lit "from_bvlProg")) («namespace».Short (implode (lit "db_vars_db_to_set")))),
            ast.App Opapp
              [Ident («namespace».Short (implode (lit "snd"))),
                ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_known_free"))),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v1"))),
                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
        Con (some («namespace».Short (implode (lit "Ln")))) []])

/- HOL4: from_closProg_env_46 = write «clos_known_closed» clos_known_closed_v from_closProg_env_45 -/
def from_closProg_env_46 : sem_env v :=
  write (implode (lit "clos_known_closed")) clos_known_closed_v from_closProg_env_45

/- HOL4: clos_known_decide_inline_v =
  Closure (merge_env from_closProg_env_46 (merge_env from_bvlProg_env_167 init_env)) «v12»
    (Fun «v13»
       (Fun «v11»
          (Fun «v10»
             (Mat (Var (Short «v13»))
                [(Pcon (SOME (Long «from_labProg» (Short «Closnoinline»))) [Pvar «v2»; Pvar «v1»],
                  If
                    (Log Andalso (App Equality [Var (Short «v11»); Con (SOME (Short «None»)) []])
                       (App (Test Equal IntT) [Var (Short «v10»); Var (Short «v1»)]))
                    (Con (SOME (Short «Inld_annotate»)) [Var (Short «v2»)]) (Con (SOME (Short «Inld_nothing»)) []));
                 (Pcon (SOME (Long «from_labProg» (Short «Clos»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
                  If
                    (Log Andalso (App Equality [Var (Short «v11»); Con (SOME (Short «None»)) []])
                       (App (Test Equal IntT) [Var (Short «v10»); Var (Short «v5»)]))
                    (If
                       (Log Andalso
                          (Log Andalso
                             (App (Test (Compare Lt) IntT)
                                [Var (Short «v3»);
                                 App (Arith Mul IntT)
                                   [App Opapp
                                      [Var
                                         (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefinline_factor»));
                                       Var (Short «v12»)]; App (Arith Add IntT) [Lit (IntLit 1); Var (Short «v10»)]]])
                             (App (Arith Not BoolT)
                                [App Opapp
                                   [Var (Short «clos_known_contains_closures»);
                                    Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]))
                          (App Opapp
                             [Var (Short «clos_known_closed»);
                              Con (SOME (Long «explorerProg» (Short «Fn»)))
                                [Lit (StrLit «»); Con (SOME (Short «None»)) []; Con (SOME (Short «None»)) [];
                                 Var (Short «v10»); Var (Short «v4»)]]))
                       (Con (SOME (Short «Inld_letinline»)) [Var (Short «v4»)])
                       (Con (SOME (Short «Inld_annotate»)) [Var (Short «v6»)])) (Con (SOME (Short «Inld_nothing»)) []));
                 (Pcon (SOME (Long «from_labProg» (Short «Tuple»))) [Pvar «v8»; Pvar «v7»],
                  Con (SOME (Short «Inld_nothing»)) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Int»))) [Pvar «v9»],Con (SOME (Short «Inld_nothing»)) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Other»))) [],Con (SOME (Short «Inld_nothing»)) []);
                 (Pcon (SOME (Long «from_labProg» (Short «Impossible»))) [],Con (SOME (Short «Inld_nothing»)) [])])))) -/
def clos_known_decide_inline_v : v :=
  Closure (merge_env from_closProg_env_46 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v13"))
      (Fun (implode (lit "v11"))
        (Fun (implode (lit "v10"))
          (Mat (Ident («namespace».Short (implode (lit "v13"))))
            [(Pcon
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Closnoinline")))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                ast.If
                  (Log Andalso
                    (ast.App Equality
                      [Ident («namespace».Short (implode (lit "v11"))),
                        Con (some («namespace».Short (implode (lit "None")))) []])
                    (ast.App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v10"))),
                        Ident («namespace».Short (implode (lit "v1")))]))
                  (Con (some («namespace».Short (implode (lit "Inld_annotate"))))
                    [Ident («namespace».Short (implode (lit "v2")))])
                  (Con (some («namespace».Short (implode (lit "Inld_nothing")))) [])),
              (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Clos")))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                    Pvar (implode (lit "v3"))],
                ast.If
                  (Log Andalso
                    (ast.App Equality
                      [Ident («namespace».Short (implode (lit "v11"))),
                        Con (some («namespace».Short (implode (lit "None")))) []])
                    (ast.App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v10"))),
                        Ident («namespace».Short (implode (lit "v5")))]))
                  (ast.If
                    (Log Andalso
                      (Log Andalso
                        (ast.App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "v3"))),
                            ast.App (Arith ast.Mul IntT)
                              [ast.App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short
                                          (implode (lit "clos_known_recordtypeconfigseldefinline_factor")))),
                                    Ident («namespace».Short (implode (lit "v12")))],
                                ast.App (Arith ast.Add IntT)
                                  [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v10")))]]])
                        (ast.App (Arith ast.Not BoolT)
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_contains_closures"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v4"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]))
                      (ast.App Opapp
                        [Ident («namespace».Short (implode (lit "clos_known_closed"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Fn")))))
                            [Lit (StrLit (implode [])), Con (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) [],
                              Ident («namespace».Short (implode (lit "v10"))),
                              Ident («namespace».Short (implode (lit "v4")))]]))
                    (Con (some («namespace».Short (implode (lit "Inld_letinline"))))
                      [Ident («namespace».Short (implode (lit "v4")))])
                    (Con (some («namespace».Short (implode (lit "Inld_annotate"))))
                      [Ident («namespace».Short (implode (lit "v6")))]))
                  (Con (some («namespace».Short (implode (lit "Inld_nothing")))) [])),
              (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Tuple")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Con (some («namespace».Short (implode (lit "Inld_nothing")))) []),
              (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Int")))))
                  [Pvar (implode (lit "v9"))],
                Con (some («namespace».Short (implode (lit "Inld_nothing")))) []),
              (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other")))))
                  [],
                Con (some («namespace».Short (implode (lit "Inld_nothing")))) []),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Impossible")))))
                  [],
                Con (some («namespace».Short (implode (lit "Inld_nothing")))) [])]))))

/- HOL4: from_closProg_env_47 = write «clos_known_decide_inline» clos_known_decide_inline_v from_closProg_env_46 -/
def from_closProg_env_47 : sem_env v :=
  write (implode (lit "clos_known_decide_inline")) clos_known_decide_inline_v from_closProg_env_46

/- HOL4: clos_known_dec_inline_factor_v =
  Closure (merge_env from_closProg_env_47 (merge_env from_bvlProg_env_167 init_env)) «v1»
    (App Opapp
       [App Opapp
          [Var (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefinline_factor_fupd»));
           App Opapp
             [Var (Short «const»);
              App (Arith (Div RoundDown) IntT)
                [App Opapp
                   [Var (Long «from_labProg» (Short «clos_known_recordtypeconfigseldefinline_factor»));
                    Var (Short «v1»)]; Lit (IntLit 2)]]]; Var (Short «v1»)]) -/
def clos_known_dec_inline_factor_v : v :=
  Closure (merge_env from_closProg_env_47 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v1"))
    (ast.App Opapp
      [ast.App Opapp
          [Ident
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "clos_known_recordtypeconfigseldefinline_factor_fupd")))),
            ast.App Opapp
              [Ident («namespace».Short (implode (lit "const"))),
                ast.App (Arith (ast.Div RoundDown) IntT)
                  [ast.App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "clos_known_recordtypeconfigseldefinline_factor")))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Lit (IntLit (int_of_num 2))]]],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_closProg_env_48 = write «clos_known_dec_inline_factor» clos_known_dec_inline_factor_v from_closProg_env_47 -/
def from_closProg_env_48 : sem_env v :=
  write (implode (lit "clos_known_dec_inline_factor")) clos_known_dec_inline_factor_v from_closProg_env_47

/- HOL4: closlang_pure_op_v =
  Closure (merge_env from_closProg_env_48 (merge_env from_bvlProg_env_167 init_env)) «v32»
    (Mat (Var (Short «v32»))
       [(Pcon (SOME (Long «explorerProg» (Short «Label»))) [Pvar «v1»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Ffi»))) [Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Intop»))) [Pvar «v3»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Wordop»))) [Pvar «v4»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Blockop»))) [Pvar «v17»],
         Mat (Var (Short «v17»))
           [(Pcon (SOME (Long «explorerProg» (Short «Cons_1»))) [Pvar «v5»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Elemat»))) [Pvar «v6»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tagleneq_1»))) [Pvar «v8»; Pvar «v7»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Leneq_1»))) [Pvar «v9»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tageq»))) [Pvar «v10»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Lengthblock»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Booltest»))) [Pvar «v11»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boolnot»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckblock»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Consextend»))) [Pvar «v12»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Fromlist»))) [Pvar «v13»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Listappend»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Constant»))) [Pvar «v14»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Equal_2»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Polycompare»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Ptrequal»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Equalconst»))) [Pvar «v15»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Build»))) [Pvar «v16»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «explorerProg» (Short «Globop»))) [Pvar «v20»],
         Mat (Var (Short «v20»))
           [(Pcon (SOME (Long «explorerProg» (Short «Global»))) [Pvar «v18»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Setglobal»))) [Pvar «v19»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Allocglobal»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Globalsptr»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Setglobalsptr»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «explorerProg» (Short «Memop»))) [Pvar «v30»],
         Mat (Var (Short «v30»))
           [(Pcon (SOME (Long «explorerProg» (Short «Ref»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Update»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «El_1»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Length»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Lengthbyte»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Refbyte»))) [Pvar «v21»],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Refarray»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Scanbyte»))) [Pvar «v22»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Derefbyte»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Updatebyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Derefbit»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Updatebit»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Concatbytevec»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Copyword»))) [Pvar «v23»],
             If (Var (Short «v23»)) (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
               (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]));
            (Pcon (SOME (Long «explorerProg» (Short «Copybyte»))) [Pvar «v24»],
             If (Var (Short «v24»)) (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
               (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]));
            (Pcon (SOME (Long «explorerProg» (Short «Fromlistbyte»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Tolistbyte»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Lengthbytevec»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Derefbytevec»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Stringcmp»))) [Pvar «v26»; Pvar «v25»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Xorbyte»))) [],
             App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckarray»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckbit»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Boundscheckbyte»))) [Pvar «v27»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Mutcons»))) [Pvar «v29»; Pvar «v28»],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Updatecons»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Finalisecons»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Long «explorerProg» (Short «Configgc»))) [],
             App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
        (Pcon (SOME (Long «explorerProg» (Short «Install»))) [],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Thunkop»))) [Pvar «v31»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def closlang_pure_op_v : v :=
  Closure (merge_env from_closProg_env_48 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v32"))
    (Mat (Ident («namespace».Short (implode (lit "v32"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Label")))))
            [Pvar (implode (lit "v1"))],
          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v2"))],
          ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Intop")))))
            [Pvar (implode (lit "v3"))],
          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Wordop")))))
            [Pvar (implode (lit "v4"))],
          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Blockop")))))
            [Pvar (implode (lit "v17"))],
          Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons_1")))))
                  [Pvar (implode (lit "v5"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Elemat")))))
                  [Pvar (implode (lit "v6"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq_1")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq_1")))))
                  [Pvar (implode (lit "v9"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tageq")))))
                  [Pvar (implode (lit "v10"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthblock")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Booltest")))))
                  [Pvar (implode (lit "v11"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Boolnot")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckblock")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Consextend")))))
                  [Pvar (implode (lit "v12"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fromlist")))))
                  [Pvar (implode (lit "v13"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Listappend")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constant")))))
                  [Pvar (implode (lit "v14"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equal_2")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Polycompare")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ptrequal")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Equalconst")))))
                  [Pvar (implode (lit "v15"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Build")))))
                  [Pvar (implode (lit "v16"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pvar (implode (lit "v20"))],
          Mat (Ident («namespace».Short (implode (lit "v20"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                  [Pvar (implode (lit "v18"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Setglobal")))))
                  [Pvar (implode (lit "v19"))],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Allocglobal")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globalsptr")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Setglobalsptr")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Memop")))))
            [Pvar (implode (lit "v30"))],
          Mat (Ident («namespace».Short (implode (lit "v30"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Ref")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Update")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El_1")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Length")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lengthbyte")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refbyte")))))
                  [Pvar (implode (lit "v21"))],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Refarray")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Scanbyte")))))
                  [Pvar (implode (lit "v22"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbyte")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebyte")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Derefbit")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatebit")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Concatbytevec")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copyword")))))
                  [Pvar (implode (lit "v23"))],
                ast.If (Ident («namespace».Short (implode (lit "v23"))))
                  (ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                  (ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Copybyte")))))
                  [Pvar (implode (lit "v24"))],
                ast.If (Ident («namespace».Short (implode (lit "v24"))))
                  (ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                  (ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Fromlistbyte")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tolistbyte")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Lengthbytevec")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Derefbytevec")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Stringcmp")))))
                  [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Xorbyte")))))
                  [],
                ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckarray")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckbit")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Boundscheckbyte")))))
                  [Pvar (implode (lit "v27"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mutcons")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Updatecons")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Finalisecons")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Configgc")))))
                  [],
                ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Install"))))) [],
          ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v31"))],
          ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_closProg_env_49 = write «closlang_pure_op» closlang_pure_op_v from_closProg_env_48 -/
def from_closProg_env_49 : sem_env v :=
  write (implode (lit "closlang_pure_op")) closlang_pure_op_v from_closProg_env_48

/- HOL4: closlang_pure_v =
  Recclosure (merge_env from_closProg_env_49 (merge_env from_bvlProg_env_167 init_env))
    [(«closlang_pure»,«v40»,
      Mat (Var (Short «v40»))
        [(Pcon (SOME (Long «explorerProg» (Short «Var_3»))) [Pvar «v2»; Pvar «v1»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «If_4»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Log Andalso
            (Log Andalso (App Opapp [Var (Short «closlang_pure»); Var (Short «v5»)])
               (App Opapp [Var (Short «closlang_pure»); Var (Short «v4»)]))
            (App Opapp [Var (Short «closlang_pure»); Var (Short «v3»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Let_3»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Log Andalso
            (App Opapp
               [App Opapp
                  [Var (Long «List» (Short «all»));
                   Fun «v7» (App Opapp [Var (Short «closlang_pure»); Var (Short «v7»)])]; Var (Short «v9»)])
            (App Opapp [Var (Short «closlang_pure»); Var (Short «v8»)]));
         (Pcon (SOME (Long «explorerProg» (Short «Raise_4»))) [Pvar «v12»; Pvar «v11»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle_2»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          App Opapp [Var (Short «closlang_pure»); Var (Short «v14»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick_4»))) [Pvar «v17»; Pvar «v16»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Call_4»))) [Pvar «v21»; Pvar «v20»; Pvar «v19»; Pvar «v18»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «App_1»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»; Pvar «v22»],
          App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Fn»))) [Pvar «v30»; Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
          App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec_1»)))
            [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»; Pvar «v31»],
          App Opapp [Var (Short «closlang_pure»); Var (Short «v31»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Op_2»))) [Pvar «v39»; Pvar «v38»; Pvar «v37»],
          Log Andalso
            (App Opapp
               [App Opapp
                  [Var (Long «List» (Short «all»));
                   Fun «v36» (App Opapp [Var (Short «closlang_pure»); Var (Short «v36»)])]; Var (Short «v37»)])
            (App Opapp [Var (Short «closlang_pure_op»); Var (Short «v38»)]))])] «closlang_pure» -/
def closlang_pure_v : v :=
  Recclosure (merge_env from_closProg_env_49 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "closlang_pure"), implode (lit "v40"),
        Mat (Ident («namespace».Short (implode (lit "v40"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_3")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If_4")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                  Pvar (implode (lit "v3"))],
              Log Andalso
                (Log Andalso
                  (ast.App Opapp
                    [Ident («namespace».Short (implode (lit "closlang_pure"))),
                      Ident («namespace».Short (implode (lit "v5")))])
                  (ast.App Opapp
                    [Ident («namespace».Short (implode (lit "closlang_pure"))),
                      Ident («namespace».Short (implode (lit "v4")))]))
                (ast.App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_pure"))),
                    Ident («namespace».Short (implode (lit "v3")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let_3")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Log Andalso
                (ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                        Fun (implode (lit "v7"))
                          (ast.App Opapp
                            [Ident («namespace».Short (implode (lit "closlang_pure"))),
                              Ident («namespace».Short (implode (lit "v7")))])],
                    Ident («namespace».Short (implode (lit "v9")))])
                (ast.App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_pure"))),
                    Ident («namespace».Short (implode (lit "v8")))])),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise_4")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle_2")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              ast.App Opapp
                [Ident («namespace».Short (implode (lit "closlang_pure"))),
                  Ident («namespace».Short (implode (lit "v14")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Call_4")))))
                [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19")),
                  Pvar (implode (lit "v18"))],
              ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App_1")))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23")),
                  Pvar (implode (lit "v22"))],
              ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fn")))))
                [Pvar (implode (lit "v30")), Pvar (implode (lit "v29")), Pvar (implode (lit "v28")),
                  Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
              ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec_1")))))
                [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
                  Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
              ast.App Opapp
                [Ident («namespace».Short (implode (lit "closlang_pure"))),
                  Ident («namespace».Short (implode (lit "v31")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Op_2")))))
                [Pvar (implode (lit "v39")), Pvar (implode (lit "v38")), Pvar (implode (lit "v37"))],
              Log Andalso
                (ast.App Opapp
                  [ast.App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                        Fun (implode (lit "v36"))
                          (ast.App Opapp
                            [Ident («namespace».Short (implode (lit "closlang_pure"))),
                              Ident («namespace».Short (implode (lit "v36")))])],
                    Ident («namespace».Short (implode (lit "v37")))])
                (ast.App Opapp
                  [Ident («namespace».Short (implode (lit "closlang_pure_op"))),
                    Ident («namespace».Short (implode (lit "v38")))]))])]
    (implode (lit "closlang_pure"))

/- HOL4: from_closProg_env_50 = write «closlang_pure» closlang_pure_v from_closProg_env_49 -/
def from_closProg_env_50 : sem_env v :=
  write (implode (lit "closlang_pure")) closlang_pure_v from_closProg_env_49

/- HOL4: backend_common_mk_cons_v =
  Closure (merge_env from_closProg_env_50 (merge_env from_bvlProg_env_167 init_env)) «v9»
    (Fun «v10»
       (Mat (Var (Short «v9»))
          [(Pcon (SOME (Long «explorerProg» (Short «Sourceloc»))) [Pvar «v4»; Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Long «explorerProg» (Short «Cons»))) [Var (Short «v9»); Var (Short «v10»)]);
           (Pcon (SOME (Long «explorerProg» (Short «Cons»))) [Pvar «v6»; Pvar «v5»],
            Con (SOME (Long «explorerProg» (Short «Cons»))) [Var (Short «v9»); Var (Short «v10»)]);
           (Pcon (SOME (Long «explorerProg» (Short «Union»))) [Pvar «v8»; Pvar «v7»],
            Con (SOME (Long «explorerProg» (Short «Cons»))) [Var (Short «v9»); Var (Short «v10»)]);
           (Pcon (SOME (Long «explorerProg» (Short «None_1»))) [],Con (SOME (Long «explorerProg» (Short «None_1»))) [])])) -/
def backend_common_mk_cons_v : v :=
  Closure (merge_env from_closProg_env_50 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v10"))
      (Mat (Ident («namespace».Short (implode (lit "v9"))))
        [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sourceloc")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3")), Pvar (implode (lit "v2")),
                Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons")))))
              [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons")))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons")))))
              [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Union")))))
              [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons")))))
              [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v10")))]),
          (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
              [],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
              [])]))

/- HOL4: from_closProg_env_51 = write «backend_common_mk_cons» backend_common_mk_cons_v from_closProg_env_50 -/
def from_closProg_env_51 : sem_env v :=
  write (implode (lit "backend_common_mk_cons")) backend_common_mk_cons_v from_closProg_env_50

/- HOL4: clos_known_mk_ticks_v =
  Recclosure (merge_env from_closProg_env_51 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_known_mk_ticks»,«v3»,
      Fun «v4»
        (Fun «v2»
           (Fun «v1»
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v1»))
                 (App Opapp
                    [App Opapp
                       [App Opapp
                          [App Opapp [Var (Short «clos_known_mk_ticks»); Var (Short «v3»)];
                           App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]];
                        App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                     Con (SOME (Long «explorerProg» (Short «Tick_4»)))
                       [App Opapp [App Opapp [Var (Short «backend_common_mk_cons»); Var (Short «v3»)]; Var (Short «v4»)];
                        Var (Short «v1»)]])))))] «clos_known_mk_ticks» -/
def clos_known_mk_ticks_v : v :=
  Recclosure (merge_env from_closProg_env_51 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_known_mk_ticks"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v2"))
            (Fun (implode (lit "v1"))
              (ast.If
                (ast.App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                (Ident («namespace».Short (implode (lit "v1"))))
                (ast.App Opapp
                  [ast.App Opapp
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "clos_known_mk_ticks"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            ast.App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]],
                        ast.App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))]],
                    Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick_4")))))
                      [ast.App Opapp
                          [ast.App Opapp
                              [Ident («namespace».Short (implode (lit "backend_common_mk_cons"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v1")))]])))))]
    (implode (lit "clos_known_mk_ticks"))

/- HOL4: from_closProg_env_52 = write «clos_known_mk_ticks» clos_known_mk_ticks_v from_closProg_env_51 -/
def from_closProg_env_52 : sem_env v :=
  write (implode (lit "clos_known_mk_ticks")) clos_known_mk_ticks_v from_closProg_env_51

/- HOL4: clos_known_clos_approx_v =
  Closure (merge_env from_closProg_env_52 (merge_env from_bvlProg_env_167 init_env)) «v4»
    (Fun «v3»
       (Fun «v5»
          (Fun «v2»
             (Mat (App Opapp [App Opapp [Var (Short «clos_known_get_size_sc»); Var (Short «v4»)]; Var (Short «v2»)])
                [(Pcon (SOME (Short «None»)) [],
                  Con (SOME (Long «from_labProg» (Short «Closnoinline»))) [Var (Short «v3»); Var (Short «v5»)]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con (SOME (Long «from_labProg» (Short «Clos»)))
                    [Var (Short «v3»); Var (Short «v5»); Var (Short «v2»); Var (Short «v1»)])])))) -/
def clos_known_clos_approx_v : v :=
  Closure (merge_env from_closProg_env_52 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v2"))
          (Mat
            (ast.App Opapp
              [ast.App Opapp
                  [Ident («namespace».Short (implode (lit "clos_known_get_size_sc"))),
                    Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v2")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con
                  (some
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "Closnoinline")))))
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v5")))]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Clos")))))
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v5"))),
                    Ident («namespace».Short (implode (lit "v2"))),
                    Ident («namespace».Short (implode (lit "v1")))])]))))

/- HOL4: from_closProg_env_53 = write «clos_known_clos_approx» clos_known_clos_approx_v from_closProg_env_52 -/
def from_closProg_env_53 : sem_env v :=
  write (implode (lit "clos_known_clos_approx")) clos_known_clos_approx_v from_closProg_env_52

/- HOL4: clos_known_clos_gen_noinline_v =
  Recclosure (merge_env from_closProg_env_53 (merge_env from_bvlProg_env_167 init_env))
    [(«clos_known_clos_gen_noinline»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v4»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «from_labProg» (Short «Closnoinline»)))
                         [App (Arith Add IntT)
                            [Var (Short «v5»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v6»)]];
                          Var (Short «v2»)];
                       App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «clos_known_clos_gen_noinline»); Var (Short «v5»)];
                             App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]]; Var (Short «v3»)]])])])))]
    «clos_known_clos_gen_noinline» -/
def clos_known_clos_gen_noinline_v : v :=
  Recclosure (merge_env from_closProg_env_53 (merge_env from_bvlProg_env_167 init_env))
    [(implode (lit "clos_known_clos_gen_noinline"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Closnoinline")))))
                              [ast.App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    ast.App (Arith ast.Mul IntT)
                                      [Lit (IntLit (int_of_num 2)), Ident («namespace».Short (implode (lit "v6")))]],
                                Ident («namespace».Short (implode (lit "v2")))],
                            ast.App Opapp
                              [ast.App Opapp
                                  [ast.App Opapp
                                      [Ident («namespace».Short (implode (lit "clos_known_clos_gen_noinline"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    ast.App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))]],
                                Ident («namespace».Short (implode (lit "v3")))]])])])))]
    (implode (lit "clos_known_clos_gen_noinline"))

/- HOL4: from_closProg_env_54 = write «clos_known_clos_gen_noinline» clos_known_clos_gen_noinline_v from_closProg_env_53 -/
def from_closProg_env_54 : sem_env v :=
  write (implode (lit "clos_known_clos_gen_noinline")) clos_known_clos_gen_noinline_v from_closProg_env_53

/- HOL4: clos_known_isglobal_v =
  Closure (merge_env from_closProg_env_54 (merge_env from_bvlProg_env_167 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Long «explorerProg» (Short «Globop»)))
           [Pcon (SOME (Long «explorerProg» (Short «Global»))) [Pvar «v3»]],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pvar «v6»,App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def clos_known_isglobal_v : v :=
  Closure (merge_env from_closProg_env_54 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globop")))))
            [Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Global")))))
                [Pvar (implode (lit "v3"))]],
          ast.App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pvar (implode (lit "v6")),
          ast.App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: from_closProg_env_55 = write «clos_known_isglobal» clos_known_isglobal_v from_closProg_env_54 -/
def from_closProg_env_55 : sem_env v :=
  write (implode (lit "clos_known_isglobal")) clos_known_isglobal_v from_closProg_env_54

/- HOL4: clos_known_go_destapx_v =
  Closure (merge_env from_closProg_env_55 (merge_env from_bvlProg_env_167 init_env)) «v10»
    (Mat (Var (Short «v10»))
       [(Pcon (SOME (Long «from_labProg» (Short «Closnoinline»))) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «Go_none»)) []);
        (Pcon (SOME (Long «from_labProg» (Short «Clos»))) [Pvar «v6»; Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Con (SOME (Short «Go_none»)) []);
        (Pcon (SOME (Long «from_labProg» (Short «Tuple»))) [Pvar «v8»; Pvar «v7»],
         If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v7»)])
           (Con (SOME (Short «Go_nulltuple»)) [Var (Short «v8»)]) (Con (SOME (Short «Go_none»)) []));
        (Pcon (SOME (Long «from_labProg» (Short «Int»))) [Pvar «v9»],Con (SOME (Short «Go_int»)) [Var (Short «v9»)]);
        (Pcon (SOME (Long «from_labProg» (Short «Other»))) [],Con (SOME (Short «Go_none»)) []);
        (Pcon (SOME (Long «from_labProg» (Short «Impossible»))) [],Con (SOME (Short «Go_none»)) [])]) -/
def clos_known_go_destapx_v : v :=
  Closure (merge_env from_closProg_env_55 (merge_env from_bvlProg_env_167 init_env)) (implode (lit "v10"))
    (Mat (Ident («namespace».Short (implode (lit "v10"))))
      [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Closnoinline")))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Go_none")))) []),
        (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Clos")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "Go_none")))) []),
        (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Tuple")))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          ast.If
            (ast.App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                Ident («namespace».Short (implode (lit "v7")))])
            (Con (some («namespace».Short (implode (lit "Go_nulltuple"))))
              [Ident («namespace».Short (implode (lit "v8")))])
            (Con (some («namespace».Short (implode (lit "Go_none")))) [])),
        (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Int")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Short (implode (lit "Go_int")))) [Ident («namespace».Short (implode (lit "v9")))]),
        (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Other"))))) [],
          Con (some («namespace».Short (implode (lit "Go_none")))) []),
        (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Impossible")))))
            [],
          Con (some («namespace».Short (implode (lit "Go_none")))) [])])

/- HOL4: from_closProg_env_56 = write «clos_known_go_destapx» clos_known_go_destapx_v from_closProg_env_55 -/
def from_closProg_env_56 : sem_env v :=
  write (implode (lit "clos_known_go_destapx")) clos_known_go_destapx_v from_closProg_env_55

end from_closProg
