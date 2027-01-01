import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Bootstrap.Translation.InferProg
import CakeML.Compiler.Bootstrap.Translation.ParserProg
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Inference.InferT
import CakeML.Compiler.Inference.Unify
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
import CakeML.Semantics.TypeSystem
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.ParserProg20
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace inferProg
open HOL
open AstProg (LOCS_TYPE)
open MapProg (FMAP_TYPE)
open ast (Andalso App Arith BoolT CharT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let ListAppend Lit Log Lt Mat Opapp Orelse Pcon Pvar StrLit Strcat Test arith exp locs lop op opb pat prim_type test)
open from_labProg (NAMESPACE_NAMESPACE_TYPE)
open infer (inf_env infer_st loc_err_info start_type_id)
open infer_t (Infer_Tapp Infer_Tuvar Infer_Tvar_db infer_t)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM PAIR_TYPE STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open parserProg (parserProg_env_132)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open std_prelude (OPTION_TYPE)
open typeSystem (Tapp Tarray_num Tbool_num Tchar_num Tdouble_num Texn_num Tfn_num Tint_num Tlist_num Tref_num Tstring_num Ttup_num Tvar Tvar_db Tvector_num Tword64_num Tword8_num Tword8array_num t)
open unify (t_wfs)

/- HOL4: inferProg_env =
  write_cons «Infer_tuvar» (1,TypeStamp «Infer_tuvar» 177 2)
    (write_cons «Infer_tapp» (2,TypeStamp «Infer_tapp» 177 1)
       (write_cons «Infer_tvar_db» (1,TypeStamp «Infer_tvar_db» 177 0) empty_env)) -/
def inferProg_env : sem_env v :=
  write_cons (implode (lit "Infer_tuvar")) (1, TypeStamp (implode (lit "Infer_tuvar")) 177 2)
    (write_cons (implode (lit "Infer_tapp")) (2, TypeStamp (implode (lit "Infer_tapp")) 177 1)
      (write_cons (implode (lit "Infer_tvar_db")) (1, TypeStamp (implode (lit "Infer_tvar_db")) 177 0) empty_env))

/- HOL4: t_vwalk_v =
  Recclosure (merge_env inferProg_env (merge_env parserProg_env_132 init_env))
    [(«t_vwalk»,«v6»,
      Fun «v7»
        (Mat (App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v6»)]; Var (Short «v7»)])
           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Infer_tuvar»)) [Var (Short «v7»)]);
            (Pcon (SOME (Short «Some»)) [Pvar «v5»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v1»)]);
                (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v3»; Pvar «v2»],
                 Con (SOME (Short «Infer_tapp»)) [Var (Short «v3»); Var (Short «v2»)]);
                (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v4»],
                 App Opapp [App Opapp [Var (Short «t_vwalk»); Var (Short «v6»)]; Var (Short «v4»)])])]))] «t_vwalk» -/
def t_vwalk_v : v :=
  Recclosure (merge_env inferProg_env (merge_env parserProg_env_132 init_env))
    [(implode (lit "t_vwalk"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "lookup")))),
                    Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v7")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                  [Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                        [Ident («namespace».Short (implode (lit "v1")))]),
                    (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))]),
                    (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v4"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "t_vwalk"))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v4")))])])]))]
    (implode (lit "t_vwalk"))

/- HOL4: inferProg_env_0 = write «t_vwalk» t_vwalk_v inferProg_env -/
def inferProg_env_0 : sem_env v := write (implode (lit "t_vwalk")) t_vwalk_v inferProg_env

/- HOL4: t_walk_v =
  Closure (merge_env inferProg_env_0 (merge_env parserProg_env_132 init_env)) «v6»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v1»)]);
           (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v3»; Pvar «v2»],
            Con (SOME (Short «Infer_tapp»)) [Var (Short «v3»); Var (Short «v2»)]);
           (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v4»],
            App Opapp [App Opapp [Var (Short «t_vwalk»); Var (Short «v6»)]; Var (Short «v4»)])])) -/
def t_walk_v : v :=
  Closure (merge_env inferProg_env_0 (merge_env parserProg_env_132 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
              [Ident («namespace».Short (implode (lit "v1")))]),
          (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            Con (some («namespace».Short (implode (lit "Infer_tapp"))))
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))]),
          (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v4"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "t_vwalk"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v4")))])]))

/- HOL4: inferProg_env_1 = write «t_walk» t_walk_v inferProg_env_0 -/
def inferProg_env_1 : sem_env v := write (implode (lit "t_walk")) t_walk_v inferProg_env_0

/- HOL4: t_walkstar_v =
  Recclosure (merge_env inferProg_env_1 (merge_env parserProg_env_132 init_env))
    [(«t_walkstar»,«v6»,
      Fun «v7»
        (Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v6»)]; Var (Short «v7»)])
           [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v1»)]);
            (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v4»; Pvar «v3»],
             Con (SOME (Short «Infer_tapp»))
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v2» (App Opapp [App Opapp [Var (Short «t_walkstar»); Var (Short «v6»)]; Var (Short «v2»)])];
                   Var (Short «v4»)]; Var (Short «v3»)]);
            (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v5»],Con (SOME (Short «Infer_tuvar»)) [Var (Short «v5»)])]))]
    «t_walkstar» -/
def t_walkstar_v : v :=
  Recclosure (merge_env inferProg_env_1 (merge_env parserProg_env_132 init_env))
    [(implode (lit "t_walkstar"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "t_walk"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v7")))])
            [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                  [Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v2"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "t_walkstar"))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v2")))])],
                        Ident («namespace».Short (implode (lit "v4")))],
                    Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                  [Ident («namespace».Short (implode (lit "v5")))])]))]
    (implode (lit "t_walkstar"))

/- HOL4: inferProg_env_2 = write «t_walkstar» t_walkstar_v inferProg_env_1 -/
def inferProg_env_2 : sem_env v := write (implode (lit "t_walkstar")) t_walkstar_v inferProg_env_1

/- HOL4: t_oc_v =
  Recclosure (merge_env inferProg_env_2 (merge_env parserProg_env_132 init_env))
    [(«t_oc»,«v6»,
      Fun «v7»
        (Fun «v8»
           (Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v6»)]; Var (Short «v7»)])
              [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v4»; Pvar «v3»],
                App Opapp
                  [App Opapp [Var (Long «List» (Short «exists»)); Var (Short «id»)];
                   App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»));
                         Fun «v2»
                           (App Opapp
                              [App Opapp [App Opapp [Var (Short «t_oc»); Var (Short «v6»)]; Var (Short «v2»)];
                               Var (Short «v8»)])]; Var (Short «v4»)]]);
               (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v5»],App (Test Equal IntT) [Var (Short «v8»); Var (Short «v5»)])])))]
    «t_oc» -/
def t_oc_v : v :=
  Recclosure (merge_env inferProg_env_2 (merge_env parserProg_env_132 init_env))
    [(implode (lit "t_oc"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Fun (implode (lit "v8"))
            (Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "t_walk"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Ident («namespace».Short (implode (lit "v7")))])
              [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "exists")))),
                          Ident («namespace».Short (implode (lit "id")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Fun (implode (lit "v2"))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "t_oc"))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Ident («namespace».Short (implode (lit "v2")))],
                                    Ident («namespace».Short (implode (lit "v8")))])],
                          Ident («namespace».Short (implode (lit "v4")))]]),
                (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v5"))],
                  App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v8"))),
                      Ident («namespace».Short (implode (lit "v5")))])])))]
    (implode (lit "t_oc"))

/- HOL4: inferProg_env_3 = write «t_oc» t_oc_v inferProg_env_2 -/
def inferProg_env_3 : sem_env v := write (implode (lit "t_oc")) t_oc_v inferProg_env_2

/- HOL4: t_ext_s_check_v =
  Closure (merge_env inferProg_env_3 (merge_env parserProg_env_132 init_env)) «v1»
    (Fun «v3»
       (Fun «v2»
          (If
             (App Opapp
                [App Opapp [App Opapp [Var (Short «t_oc»); Var (Short «v1»)]; Var (Short «v2»)]; Var (Short «v3»)])
             (Con (SOME (Short «None»)) [])
             (Con (SOME (Short «Some»))
                [App Opapp
                   [App Opapp [Var (Short «fupdate_2»); Var (Short «v1»)];
                    Con NONE [Var (Short «v3»); Var (Short «v2»)]]])))) -/
def t_ext_s_check_v : v :=
  Closure (merge_env inferProg_env_3 (merge_env parserProg_env_132 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (If
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "t_oc"))), Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v3")))])
          (Con (some («namespace».Short (implode (lit "None")))) [])
          (Con (some («namespace».Short (implode (lit "Some"))))
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "fupdate_2"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Ident («namespace».Short (implode (lit "v2")))]]]))))

/- HOL4: inferProg_env_4 = write «t_ext_s_check» t_ext_s_check_v inferProg_env_3 -/
def inferProg_env_4 : sem_env v := write (implode (lit "t_ext_s_check")) t_ext_s_check_v inferProg_env_3

/- HOL4: t_unify_v =
  Recclosure (merge_env inferProg_env_4 (merge_env parserProg_env_132 init_env))
    [(«t_unify»,«v17»,
      Fun «v18»
        (Fun «v19»
           (Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v18»)])
              [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v5»],
                Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v19»)])
                  [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
                    If (App (Test Equal IntT) [Var (Short «v5»); Var (Short «v1»)])
                      (Con (SOME (Short «Some»)) [Var (Short «v17»)]) (Con (SOME (Short «None»)) []));
                   (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v4»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v4»)];
                       Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v5»)]])]);
               (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v11»; Pvar «v10»],
                Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v19»)])
                  [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v6»],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v8»; Pvar «v7»],
                    If (App (Test Equal IntT) [Var (Short «v10»); Var (Short «v7»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «ts_unify»); Var (Short «v17»)]; Var (Short «v11»)];
                          Var (Short «v8»)]) (Con (SOME (Short «None»)) []));
                   (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v9»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v9»)];
                       Con (SOME (Short «Infer_tapp»)) [Var (Short «v11»); Var (Short «v10»)]])]);
               (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v16»],
                Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v19»)])
                  [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v12»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v16»)];
                       Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v12»)]]);
                   (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v14»; Pvar «v13»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v16»)];
                       Con (SOME (Short «Infer_tapp»)) [Var (Short «v14»); Var (Short «v13»)]]);
                   (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v15»],
                    Con (SOME (Short «Some»))
                      [If (App (Test Equal IntT) [Var (Short «v16»); Var (Short «v15»)]) (Var (Short «v17»))
                         (App Opapp
                            [App Opapp [Var (Short «fupdate_2»); Var (Short «v17»)];
                             Con NONE [Var (Short «v16»); Con (SOME (Short «Infer_tuvar»)) [Var (Short «v15»)]]])])])])));
     («ts_unify»,«v9»,
      Fun «v10»
        (Fun «v8»
           (Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Var (Short «v9»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) [])]);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                    Mat
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «t_unify»); Var (Short «v9»)]; Var (Short «v7»)];
                          Var (Short «v5»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                        App Opapp
                          [App Opapp [App Opapp [Var (Short «ts_unify»); Var (Short «v3»)]; Var (Short «v6»)];
                           Var (Short «v4»)])])])])))] «t_unify» -/
def t_unify_v : v :=
  Recclosure (merge_env inferProg_env_4 (merge_env parserProg_env_132 init_env))
    [(implode (lit "t_unify"), implode (lit "v17"),
        Fun (implode (lit "v18"))
          (Fun (implode (lit "v19"))
            (Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "t_walk"))),
                      Ident («namespace».Short (implode (lit "v17")))],
                  Ident («namespace».Short (implode (lit "v18")))])
              [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v5"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "t_walk"))),
                            Ident («namespace».Short (implode (lit "v17")))],
                        Ident («namespace».Short (implode (lit "v19")))])
                    [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                        If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v1")))])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "v17")))])
                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                          [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                              [Ident («namespace».Short (implode (lit "v5")))]])]),
                (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "t_walk"))),
                            Ident («namespace».Short (implode (lit "v17")))],
                        Ident («namespace».Short (implode (lit "v19")))])
                    [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v6"))],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Ident («namespace».Short (implode (lit "v7")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ts_unify"))),
                                      Ident («namespace».Short (implode (lit "v17")))],
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Ident («namespace».Short (implode (lit "v8")))])
                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v9"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v9")))],
                            Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v10")))]])]),
                (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v16"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "t_walk"))),
                            Ident («namespace».Short (implode (lit "v17")))],
                        Ident («namespace».Short (implode (lit "v19")))])
                    [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v12"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v16")))],
                            Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                              [Ident («namespace».Short (implode (lit "v12")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                          [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v16")))],
                            Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                              [Ident («namespace».Short (implode (lit "v14"))),
                                Ident («namespace».Short (implode (lit "v13")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v15"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v16"))),
                                  Ident («namespace».Short (implode (lit "v15")))])
                              (Ident («namespace».Short (implode (lit "v17"))))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "fupdate_2"))),
                                      Ident («namespace».Short (implode (lit "v17")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v16"))),
                                      Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]])])])]))),
      (implode (lit "ts_unify"), implode (lit "v9"),
        Fun (implode (lit "v10"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "v9")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "t_unify"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v5")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "ts_unify"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v4")))])])])])))]
    (implode (lit "t_unify"))

/- HOL4: ts_unify_v =
  Recclosure (merge_env inferProg_env_4 (merge_env parserProg_env_132 init_env))
    [(«t_unify»,«v17»,
      Fun «v18»
        (Fun «v19»
           (Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v18»)])
              [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v5»],
                Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v19»)])
                  [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
                    If (App (Test Equal IntT) [Var (Short «v5»); Var (Short «v1»)])
                      (Con (SOME (Short «Some»)) [Var (Short «v17»)]) (Con (SOME (Short «None»)) []));
                   (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v4»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v4»)];
                       Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v5»)]])]);
               (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v11»; Pvar «v10»],
                Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v19»)])
                  [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v6»],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v8»; Pvar «v7»],
                    If (App (Test Equal IntT) [Var (Short «v10»); Var (Short «v7»)])
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «ts_unify»); Var (Short «v17»)]; Var (Short «v11»)];
                          Var (Short «v8»)]) (Con (SOME (Short «None»)) []));
                   (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v9»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v9»)];
                       Con (SOME (Short «Infer_tapp»)) [Var (Short «v11»); Var (Short «v10»)]])]);
               (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v16»],
                Mat (App Opapp [App Opapp [Var (Short «t_walk»); Var (Short «v17»)]; Var (Short «v19»)])
                  [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v12»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v16»)];
                       Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v12»)]]);
                   (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v14»; Pvar «v13»],
                    App Opapp
                      [App Opapp [App Opapp [Var (Short «t_ext_s_check»); Var (Short «v17»)]; Var (Short «v16»)];
                       Con (SOME (Short «Infer_tapp»)) [Var (Short «v14»); Var (Short «v13»)]]);
                   (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v15»],
                    Con (SOME (Short «Some»))
                      [If (App (Test Equal IntT) [Var (Short «v16»); Var (Short «v15»)]) (Var (Short «v17»))
                         (App Opapp
                            [App Opapp [Var (Short «fupdate_2»); Var (Short «v17»)];
                             Con NONE [Var (Short «v16»); Con (SOME (Short «Infer_tuvar»)) [Var (Short «v15»)]]])])])])));
     («ts_unify»,«v9»,
      Fun «v10»
        (Fun «v8»
           (Mat (Var (Short «v10»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Var (Short «v9»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) [])]);
               (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                    Mat
                      (App Opapp
                         [App Opapp [App Opapp [Var (Short «t_unify»); Var (Short «v9»)]; Var (Short «v7»)];
                          Var (Short «v5»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                        App Opapp
                          [App Opapp [App Opapp [Var (Short «ts_unify»); Var (Short «v3»)]; Var (Short «v6»)];
                           Var (Short «v4»)])])])])))] «ts_unify» -/
def ts_unify_v : v :=
  Recclosure (merge_env inferProg_env_4 (merge_env parserProg_env_132 init_env))
    [(implode (lit "t_unify"), implode (lit "v17"),
        Fun (implode (lit "v18"))
          (Fun (implode (lit "v19"))
            (Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "t_walk"))),
                      Ident («namespace».Short (implode (lit "v17")))],
                  Ident («namespace».Short (implode (lit "v18")))])
              [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v5"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "t_walk"))),
                            Ident («namespace».Short (implode (lit "v17")))],
                        Ident («namespace».Short (implode (lit "v19")))])
                    [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                        If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v1")))])
                          (Con (some («namespace».Short (implode (lit "Some"))))
                            [Ident («namespace».Short (implode (lit "v17")))])
                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                          [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v4")))],
                            Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                              [Ident («namespace».Short (implode (lit "v5")))]])]),
                (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "t_walk"))),
                            Ident («namespace».Short (implode (lit "v17")))],
                        Ident («namespace».Short (implode (lit "v19")))])
                    [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v6"))],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Ident («namespace».Short (implode (lit "v7")))])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "ts_unify"))),
                                      Ident («namespace».Short (implode (lit "v17")))],
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Ident («namespace».Short (implode (lit "v8")))])
                          (Con (some («namespace».Short (implode (lit "None")))) [])),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v9"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v9")))],
                            Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v10")))]])]),
                (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v16"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "t_walk"))),
                            Ident («namespace».Short (implode (lit "v17")))],
                        Ident («namespace».Short (implode (lit "v19")))])
                    [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v12"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v16")))],
                            Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                              [Ident («namespace».Short (implode (lit "v12")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                          [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "t_ext_s_check"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v16")))],
                            Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                              [Ident («namespace».Short (implode (lit "v14"))),
                                Ident («namespace».Short (implode (lit "v13")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v15"))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v16"))),
                                  Ident («namespace».Short (implode (lit "v15")))])
                              (Ident («namespace».Short (implode (lit "v17"))))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "fupdate_2"))),
                                      Ident («namespace».Short (implode (lit "v17")))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v16"))),
                                      Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                                        [Ident («namespace».Short (implode (lit "v15")))]]])])])]))),
      (implode (lit "ts_unify"), implode (lit "v9"),
        Fun (implode (lit "v10"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v10"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "v9")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con (some («namespace».Short (implode (lit "None")))) [])]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "t_unify"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v5")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "ts_unify"))),
                                          Ident («namespace».Short (implode (lit "v3")))],
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  Ident («namespace».Short (implode (lit "v4")))])])])])))]
    (implode (lit "ts_unify"))

/- HOL4: inferProg_env_5 = write «t_unify» t_unify_v (write «ts_unify» ts_unify_v inferProg_env_4) -/
def inferProg_env_5 : sem_env v :=
  write (implode (lit "t_unify")) t_unify_v (write (implode (lit "ts_unify")) ts_unify_v inferProg_env_4)

/- HOL4: alist_nub_v =
  Recclosure (merge_env inferProg_env_5 (merge_env parserProg_env_132 init_env))
    [(«alist_nub»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
          Mat (Var (Short «v5»))
            [(Pcon NONE [Pvar «v3»; Pvar «v2»],
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «v3»); Var (Short «v2»)];
                 App Opapp
                   [Var (Short «alist_nub»);
                    App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «filter»));
                          Fun «v1»
                            (App (Arith Not BoolT)
                               [App Equality [Var (Short «v3»); App Opapp [Var (Short «fst»); Var (Short «v1»)]]])];
                       Var (Short «v4»)]]])])])] «alist_nub» -/
def alist_nub_v : v :=
  Recclosure (merge_env inferProg_env_5 (merge_env parserProg_env_132 init_env))
    [(implode (lit "alist_nub"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "alist_nub"))),
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "filter")))),
                                    Fun (implode (lit "v1"))
                                      (App (Arith ast.Not BoolT)
                                        [App Equality
                                            [Ident («namespace».Short (implode (lit "v3"))),
                                              App Opapp
                                                [Ident («namespace».Short (implode (lit "fst"))),
                                                  Ident («namespace».Short (implode (lit "v1")))]]])],
                                Ident («namespace».Short (implode (lit "v4")))]]])])])]
    (implode (lit "alist_nub"))

/- HOL4: inferProg_env_6 = write «alist_nub» alist_nub_v inferProg_env_5 -/
def inferProg_env_6 : sem_env v := write (implode (lit "alist_nub")) alist_nub_v inferProg_env_5

/- HOL4: inner_ns_nubs_v =
  Recclosure (merge_env inferProg_env_6 (merge_env parserProg_env_132 init_env))
    [(«ns_nub»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «from_labProg» (Short «Bind_1»)))
            [App Opapp [Var (Short «alist_nub»); Var (Short «v2»)];
             App Opapp [Var (Short «alist_nub»); App Opapp [Var (Short «inner_ns_nubs»); Var (Short «v1»)]]])]);
     («inner_ns_nubs»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «v2»); App Opapp [Var (Short «ns_nub»); Var (Short «v1»)]];
                 App Opapp [Var (Short «inner_ns_nubs»); Var (Short «v3»)]])])])] «inner_ns_nubs» -/
def inner_ns_nubs_v : v :=
  Recclosure (merge_env inferProg_env_6 (merge_env parserProg_env_132 init_env))
    [(implode (lit "ns_nub"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "alist_nub"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "alist_nub"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "inner_ns_nubs"))),
                          Ident («namespace».Short (implode (lit "v1")))]]])]),
      (implode (lit "inner_ns_nubs"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v2"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "ns_nub"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "inner_ns_nubs"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "inner_ns_nubs"))

/- HOL4: ns_nub_v =
  Recclosure (merge_env inferProg_env_6 (merge_env parserProg_env_132 init_env))
    [(«ns_nub»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «from_labProg» (Short «Bind_1»)))
            [App Opapp [Var (Short «alist_nub»); Var (Short «v2»)];
             App Opapp [Var (Short «alist_nub»); App Opapp [Var (Short «inner_ns_nubs»); Var (Short «v1»)]]])]);
     («inner_ns_nubs»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «v2»); App Opapp [Var (Short «ns_nub»); Var (Short «v1»)]];
                 App Opapp [Var (Short «inner_ns_nubs»); Var (Short «v3»)]])])])] «ns_nub» -/
def ns_nub_v : v :=
  Recclosure (merge_env inferProg_env_6 (merge_env parserProg_env_132 init_env))
    [(implode (lit "ns_nub"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "alist_nub"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "alist_nub"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "inner_ns_nubs"))),
                          Ident («namespace».Short (implode (lit "v1")))]]])]),
      (implode (lit "inner_ns_nubs"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v2"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "ns_nub"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "inner_ns_nubs"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "ns_nub"))

/- HOL4: inferProg_env_7 = write «ns_nub» ns_nub_v (write «inner_ns_nubs» inner_ns_nubs_v inferProg_env_6) -/
def inferProg_env_7 : sem_env v :=
  write (implode (lit "ns_nub")) ns_nub_v (write (implode (lit "inner_ns_nubs")) inner_ns_nubs_v inferProg_env_6)

/- HOL4: id_to_string_v =
  Recclosure (merge_env inferProg_env_7 (merge_env parserProg_env_132 init_env))
    [(«id_to_string»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
          App Strcat
            [Con (SOME (Short «::»))
               [Var (Short «v3»);
                Con (SOME (Short «::»))
                  [Lit (StrLit «.»);
                   Con (SOME (Short «::»))
                     [App Opapp [Var (Short «id_to_string»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]])])]
    «id_to_string» -/
def id_to_string_v : v :=
  Recclosure (merge_env inferProg_env_7 (merge_env parserProg_env_132 init_env))
    [(implode (lit "id_to_string"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [Pvar (implode (lit "v1"))],
              Ident («namespace».Short (implode (lit "v1")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Strcat
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Lit (StrLit (implode (lit "."))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "id_to_string"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])])]
    (implode (lit "id_to_string"))

/- HOL4: inferProg_env_8 = write «id_to_string» id_to_string_v inferProg_env_7 -/
def inferProg_env_8 : sem_env v := write (implode (lit "id_to_string")) id_to_string_v inferProg_env_7

/- HOL4: inferProg_env_9 =
  write_cons «Tapp» (2,TypeStamp «Tapp» 178 2)
    (write_cons «Tvar_db» (1,TypeStamp «Tvar_db» 178 1)
       (write_cons «Tvar» (1,TypeStamp «Tvar» 178 0) inferProg_env_8)) -/
def inferProg_env_9 : sem_env v :=
  write_cons (implode (lit "Tapp")) (2, TypeStamp (implode (lit "Tapp")) 178 2)
    (write_cons (implode (lit "Tvar_db")) (1, TypeStamp (implode (lit "Tvar_db")) 178 1)
      (write_cons (implode (lit "Tvar")) (1, TypeStamp (implode (lit "Tvar")) 178 0) inferProg_env_8))

/- HOL4: inferProg_env_10 =
  write_cons «Recordtypeloc_err_info» (2,TypeStamp «Recordtypeloc_err_info» 179 0) inferProg_env_9 -/
def inferProg_env_10 : sem_env v :=
  write_cons (implode (lit "Recordtypeloc_err_info")) (2, TypeStamp (implode (lit "Recordtypeloc_err_info")) 179 0)
    inferProg_env_9

/- HOL4: recordtypeloc_err_infoseldefloc_v =
  Closure (merge_env inferProg_env_10 (merge_env parserProg_env_132 init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeloc_err_info»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypeloc_err_infoseldefloc_v : v :=
  Closure (merge_env inferProg_env_10 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: inferProg_env_11 = write «recordtypeloc_err_infoseldefloc» recordtypeloc_err_infoseldefloc_v inferProg_env_10 -/
def inferProg_env_11 : sem_env v :=
  write (implode (lit "recordtypeloc_err_infoseldefloc")) recordtypeloc_err_infoseldefloc_v inferProg_env_10

/- HOL4: recordtypeloc_err_infoseldeferr_v =
  Closure (merge_env inferProg_env_11 (merge_env parserProg_env_132 init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypeloc_err_info»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeloc_err_infoseldeferr_v : v :=
  Closure (merge_env inferProg_env_11 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: inferProg_env_12 = write «recordtypeloc_err_infoseldeferr» recordtypeloc_err_infoseldeferr_v inferProg_env_11 -/
def inferProg_env_12 : sem_env v :=
  write (implode (lit "recordtypeloc_err_infoseldeferr")) recordtypeloc_err_infoseldeferr_v inferProg_env_11

/- HOL4: recordtypeloc_err_infoseldefloc_fupd_v =
  Closure (merge_env inferProg_env_12 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeloc_err_info»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeloc_err_info»))
              [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypeloc_err_infoseldefloc_fupd_v : v :=
  Closure (merge_env inferProg_env_12 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: inferProg_env_13 =
  write «recordtypeloc_err_infoseldefloc_fupd» recordtypeloc_err_infoseldefloc_fupd_v inferProg_env_12 -/
def inferProg_env_13 : sem_env v :=
  write (implode (lit "recordtypeloc_err_infoseldefloc_fupd")) recordtypeloc_err_infoseldefloc_fupd_v inferProg_env_12

/- HOL4: recordtypeloc_err_infoseldeferr_fupd_v =
  Closure (merge_env inferProg_env_13 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypeloc_err_info»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeloc_err_info»))
              [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])])) -/
def recordtypeloc_err_infoseldeferr_fupd_v : v :=
  Closure (merge_env inferProg_env_13 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeloc_err_info"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: inferProg_env_14 =
  write «recordtypeloc_err_infoseldeferr_fupd» recordtypeloc_err_infoseldeferr_fupd_v inferProg_env_13 -/
def inferProg_env_14 : sem_env v :=
  write (implode (lit "recordtypeloc_err_infoseldeferr_fupd")) recordtypeloc_err_infoseldeferr_fupd_v inferProg_env_13

/- HOL4: lookup_st_ex_v =
  Closure (merge_env inferProg_env_14 (merge_env parserProg_env_132 init_env)) «v5»
    (Fun «v2»
       (Fun «v3»
          (Fun «v4»
             (Fun «v6»
                (Mat
                   (App Opapp
                      [App Opapp [Var (Long «from_cakeProg» (Short «namespace_nslookup»)); Var (Short «v4»)];
                       Var (Short «v3»)])
                   [(Pcon (SOME (Short «None»)) [],
                     Con NONE
                       [Con (SOME (Short «M_failure»))
                          [Con NONE
                             [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v5»)];
                              App Strcat
                                [Con (SOME (Short «::»))
                                   [Lit (StrLit «Undefined »);
                                    Con (SOME (Short «::»))
                                      [Var (Short «v2»);
                                       Con (SOME (Short «::»))
                                         [Lit (StrLit «: »);
                                          Con (SOME (Short «::»))
                                            [App Opapp [Var (Short «id_to_string»); Var (Short «v3»)];
                                             Con (SOME (Short «[]»)) []]]]]]]]; Var (Short «v6»)]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                     Con NONE [Con (SOME (Short «M_success»)) [Var (Short «v1»)]; Var (Short «v6»)])]))))) -/
def lookup_st_ex_v : v :=
  Closure (merge_env inferProg_env_14 (merge_env parserProg_env_132 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Fun (implode (lit "v4"))
          (Fun (implode (lit "v6"))
            (Mat
              (App Opapp
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_cakeProg"))
                          («namespace».Short (implode (lit "namespace_nslookup")))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  Ident («namespace».Short (implode (lit "v3")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                        [Con none
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              App Strcat
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Lit (StrLit (implode (lit "Undefined "))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Lit (StrLit (implode (lit ": "))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "id_to_string"))),
                                                      Ident («namespace».Short (implode (lit "v3")))],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                      Ident («namespace».Short (implode (lit "v6")))]),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "M_success"))))
                        [Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v6")))])])))))

/- HOL4: inferProg_env_15 = write «lookup_st_ex» lookup_st_ex_v inferProg_env_14 -/
def inferProg_env_15 : sem_env v := write (implode (lit "lookup_st_ex")) lookup_st_ex_v inferProg_env_14

/- HOL4: inferProg_env_16 = write_cons «Recordtypeinfer_st» (3,TypeStamp «Recordtypeinfer_st» 180 0) inferProg_env_15 -/
def inferProg_env_16 : sem_env v :=
  write_cons (implode (lit "Recordtypeinfer_st")) (3, TypeStamp (implode (lit "Recordtypeinfer_st")) 180 0)
    inferProg_env_15

/- HOL4: recordtypeinfer_stseldefnext_uvar_v =
  Closure (merge_env inferProg_env_16 (merge_env parserProg_env_132 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeinfer_st»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypeinfer_stseldefnext_uvar_v : v :=
  Closure (merge_env inferProg_env_16 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: inferProg_env_17 =
  write «recordtypeinfer_stseldefnext_uvar» recordtypeinfer_stseldefnext_uvar_v inferProg_env_16 -/
def inferProg_env_17 : sem_env v :=
  write (implode (lit "recordtypeinfer_stseldefnext_uvar")) recordtypeinfer_stseldefnext_uvar_v inferProg_env_16

/- HOL4: recordtypeinfer_stseldefsubst_v =
  Closure (merge_env inferProg_env_17 (merge_env parserProg_env_132 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeinfer_st»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypeinfer_stseldefsubst_v : v :=
  Closure (merge_env inferProg_env_17 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: inferProg_env_18 = write «recordtypeinfer_stseldefsubst» recordtypeinfer_stseldefsubst_v inferProg_env_17 -/
def inferProg_env_18 : sem_env v :=
  write (implode (lit "recordtypeinfer_stseldefsubst")) recordtypeinfer_stseldefsubst_v inferProg_env_17

/- HOL4: recordtypeinfer_stseldefnext_id_v =
  Closure (merge_env inferProg_env_18 (merge_env parserProg_env_132 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeinfer_st»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeinfer_stseldefnext_id_v : v :=
  Closure (merge_env inferProg_env_18 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: inferProg_env_19 = write «recordtypeinfer_stseldefnext_id» recordtypeinfer_stseldefnext_id_v inferProg_env_18 -/
def inferProg_env_19 : sem_env v :=
  write (implode (lit "recordtypeinfer_stseldefnext_id")) recordtypeinfer_stseldefnext_id_v inferProg_env_18

/- HOL4: recordtypeinfer_stseldefnext_uvar_fupd_v =
  Closure (merge_env inferProg_env_19 (merge_env parserProg_env_132 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeinfer_st»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeinfer_st»))
              [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeinfer_stseldefnext_uvar_fupd_v : v :=
  Closure (merge_env inferProg_env_19 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: inferProg_env_20 =
  write «recordtypeinfer_stseldefnext_uvar_fupd» recordtypeinfer_stseldefnext_uvar_fupd_v inferProg_env_19 -/
def inferProg_env_20 : sem_env v :=
  write (implode (lit "recordtypeinfer_stseldefnext_uvar_fupd")) recordtypeinfer_stseldefnext_uvar_fupd_v
    inferProg_env_19

/- HOL4: recordtypeinfer_stseldefsubst_fupd_v =
  Closure (merge_env inferProg_env_20 (merge_env parserProg_env_132 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeinfer_st»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeinfer_st»))
              [Var (Short «v3»); App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypeinfer_stseldefsubst_fupd_v : v :=
  Closure (merge_env inferProg_env_20 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: inferProg_env_21 =
  write «recordtypeinfer_stseldefsubst_fupd» recordtypeinfer_stseldefsubst_fupd_v inferProg_env_20 -/
def inferProg_env_21 : sem_env v :=
  write (implode (lit "recordtypeinfer_stseldefsubst_fupd")) recordtypeinfer_stseldefsubst_fupd_v inferProg_env_20

/- HOL4: recordtypeinfer_stseldefnext_id_fupd_v =
  Closure (merge_env inferProg_env_21 (merge_env parserProg_env_132 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeinfer_st»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeinfer_st»))
              [Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v4»); Var (Short «v1»)]])])) -/
def recordtypeinfer_stseldefnext_id_fupd_v : v :=
  Closure (merge_env inferProg_env_21 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeinfer_st"))))
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: inferProg_env_22 =
  write «recordtypeinfer_stseldefnext_id_fupd» recordtypeinfer_stseldefnext_id_fupd_v inferProg_env_21 -/
def inferProg_env_22 : sem_env v :=
  write (implode (lit "recordtypeinfer_stseldefnext_id_fupd")) recordtypeinfer_stseldefnext_id_fupd_v inferProg_env_21

/- HOL4: fresh_uvar_v =
  Closure (merge_env inferProg_env_22 (merge_env parserProg_env_132 init_env)) «v1_x_»
    (Con NONE
       [Con (SOME (Short «M_success»))
          [Con (SOME (Short «Infer_tuvar»))
             [App Opapp [Var (Short «recordtypeinfer_stseldefnext_uvar»); Var (Short «v1_x_»)]]];
        App Opapp
          [App Opapp
             [Var (Short «recordtypeinfer_stseldefnext_uvar_fupd»);
              App Opapp
                [Var (Short «const»);
                 App (Arith Add IntT)
                   [App Opapp [Var (Short «recordtypeinfer_stseldefnext_uvar»); Var (Short «v1_x_»)]; Lit (IntLit 1)]]];
           Var (Short «v1_x_»)]]) -/
def fresh_uvar_v : v :=
  Closure (merge_env inferProg_env_22 (merge_env parserProg_env_132 init_env)) (implode (lit "v1_x_"))
    (Con none
      [Con (some («namespace».Short (implode (lit "M_success"))))
          [Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefnext_uvar"))),
                    Ident («namespace».Short (implode (lit "v1_x_")))]]],
        App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefnext_uvar_fupd"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "const"))),
                    App (Arith ast.Add IntT)
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefnext_uvar"))),
                            Ident («namespace».Short (implode (lit "v1_x_")))],
                        Lit (IntLit (int_of_num 1))]]],
            Ident («namespace».Short (implode (lit "v1_x_")))]])

/- HOL4: inferProg_env_23 = write «fresh_uvar» fresh_uvar_v inferProg_env_22 -/
def inferProg_env_23 : sem_env v := write (implode (lit "fresh_uvar")) fresh_uvar_v inferProg_env_22

/- HOL4: n_fresh_uvar_v =
  Recclosure (merge_env inferProg_env_23 (merge_env parserProg_env_132 init_env))
    [(«n_fresh_uvar»,«v11»,
      If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
        (Fun «v1» (Con NONE [Con (SOME (Short «M_success»)) [Con (SOME (Short «[]»)) []]; Var (Short «v1»)]))
        (Fun «v10»
           (Mat (App Opapp [Var (Short «fresh_uvar»); Var (Short «v10»)])
              [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «M_success»)) [Pvar «v6»],
                    Mat
                      (App Opapp
                         [App Opapp
                            [Var (Short «n_fresh_uvar»);
                             Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v11»); Lit (IntLit 1)])
                               (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                  (Var (Short «k»)))]; Var (Short «v8»)])
                      [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                        Mat (Var (Short «v5»))
                          [(Pcon (SOME (Short «M_success»)) [Pvar «v2»],
                            Con NONE
                              [Con (SOME (Short «M_success»))
                                 [Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v2»)]]; Var (Short «v4»)]);
                           (Pcon (SOME (Short «M_failure»)) [Pvar «v3»],
                            Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v3»)]; Var (Short «v4»)])])]);
                   (Pcon (SOME (Short «M_failure»)) [Pvar «v7»],
                    Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v7»)]; Var (Short «v8»)])])])))]
    «n_fresh_uvar» -/
def n_fresh_uvar_v : v :=
  Recclosure (merge_env inferProg_env_23 (merge_env parserProg_env_132 init_env))
    [(implode (lit "n_fresh_uvar"), implode (lit "v11"),
        If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
          (Fun (implode (lit "v1"))
            (Con none
              [Con (some («namespace».Short (implode (lit "M_success"))))
                  [Con (some («namespace».Short (implode (lit "[]")))) []],
                Ident («namespace».Short (implode (lit "v1")))]))
          (Fun (implode (lit "v10"))
            (Mat
              (App Opapp
                [Ident («namespace».Short (implode (lit "fresh_uvar"))),
                  Ident («namespace».Short (implode (lit "v10")))])
              [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v6"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "n_fresh_uvar"))),
                                  Let (some (implode (lit "k")))
                                    (App (Arith ast.Sub IntT)
                                      [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 1))])
                                    (If
                                      (App (Test (Compare Lt) IntT)
                                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                              Ident («namespace».Short (implode (lit "v8")))])
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Mat (Ident («namespace».Short (implode (lit "v5"))))
                                [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                      [Pvar (implode (lit "v2"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_success"))))
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                Ident («namespace».Short (implode (lit "v2")))]],
                                        Ident («namespace».Short (implode (lit "v4")))]),
                                  (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                      [Pvar (implode (lit "v3"))],
                                    Con none
                                      [Con (some («namespace».Short (implode (lit "M_failure"))))
                                          [Ident («namespace».Short (implode (lit "v3")))],
                                        Ident («namespace».Short (implode (lit "v4")))])])]),
                      (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v7"))],
                        Con none
                          [Con (some («namespace».Short (implode (lit "M_failure"))))
                              [Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v8")))])])])))]
    (implode (lit "n_fresh_uvar"))

/- HOL4: inferProg_env_24 = write «n_fresh_uvar» n_fresh_uvar_v inferProg_env_23 -/
def inferProg_env_24 : sem_env v := write (implode (lit "n_fresh_uvar")) n_fresh_uvar_v inferProg_env_23

/- HOL4: init_infer_state_v =
  Closure (merge_env inferProg_env_24 (merge_env parserProg_env_132 init_env)) «v1»
    (App Opapp
       [App Opapp
          [Var (Short «recordtypeinfer_stseldefnext_uvar_fupd»); App Opapp [Var (Short «const»); Lit (IntLit 0)]];
        App Opapp
          [App Opapp
             [Var (Short «recordtypeinfer_stseldefsubst_fupd»); App Opapp [Var (Short «const»); Var (Short «fempty_1»)]];
           Var (Short «v1»)]]) -/
def init_infer_state_v : v :=
  Closure (merge_env inferProg_env_24 (merge_env parserProg_env_132 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefnext_uvar_fupd"))),
            App Opapp [Ident («namespace».Short (implode (lit "const"))), Lit (IntLit (int_of_num 0))]],
        App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefsubst_fupd"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "const"))),
                    Ident («namespace».Short (implode (lit "fempty_1")))]],
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: inferProg_env_25 = write «init_infer_state» init_infer_state_v inferProg_env_24 -/
def inferProg_env_25 : sem_env v :=
  write (implode (lit "init_infer_state")) init_infer_state_v inferProg_env_24

/- HOL4: init_state_v =
  Closure (merge_env inferProg_env_25 (merge_env parserProg_env_132 init_env)) «v1_x_»
    (Con NONE
       [Con (SOME (Short «M_success»)) [Con NONE []]; App Opapp [Var (Short «init_infer_state»); Var (Short «v1_x_»)]]) -/
def init_state_v : v :=
  Closure (merge_env inferProg_env_25 (merge_env parserProg_env_132 init_env)) (implode (lit "v1_x_"))
    (Con none
      [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
        App Opapp
          [Ident («namespace».Short (implode (lit "init_infer_state"))),
            Ident («namespace».Short (implode (lit "v1_x_")))]])

/- HOL4: inferProg_env_26 = write «init_state» init_state_v inferProg_env_25 -/
def inferProg_env_26 : sem_env v := write (implode (lit "init_state")) init_state_v inferProg_env_25

/- HOL4: get_next_uvar_v =
  Closure (merge_env inferProg_env_26 (merge_env parserProg_env_132 init_env)) «v1_x_»
    (Con NONE
       [Con (SOME (Short «M_success»))
          [App Opapp [Var (Short «recordtypeinfer_stseldefnext_uvar»); Var (Short «v1_x_»)]]; Var (Short «v1_x_»)]) -/
def get_next_uvar_v : v :=
  Closure (merge_env inferProg_env_26 (merge_env parserProg_env_132 init_env)) (implode (lit "v1_x_"))
    (Con none
      [Con (some («namespace».Short (implode (lit "M_success"))))
          [App Opapp
              [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefnext_uvar"))),
                Ident («namespace».Short (implode (lit "v1_x_")))]],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: inferProg_env_27 = write «get_next_uvar» get_next_uvar_v inferProg_env_26 -/
def inferProg_env_27 : sem_env v := write (implode (lit "get_next_uvar")) get_next_uvar_v inferProg_env_26

/- HOL4: infer_debruijn_subst_list_v =
  Recclosure (merge_env inferProg_env_27 (merge_env parserProg_env_132 init_env))
    [(«infer_debruijn_subst»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
             If
               (App (Test (Compare Lt) IntT)
                  [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)]])
               (App Opapp [App Opapp [Var (Short «list_el»); Var (Short «v1»)]; Var (Short «v5»)])
               (Con (SOME (Short «Infer_tvar_db»))
                  [Let (SOME «k»)
                     (App (Arith Sub IntT)
                        [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)]])
                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                        (Var (Short «k»)))]));
            (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v3»; Pvar «v2»],
             Con (SOME (Short «Infer_tapp»))
               [App Opapp [App Opapp [Var (Short «infer_debruijn_subst_list»); Var (Short «v5»)]; Var (Short «v3»)];
                Var (Short «v2»)]);
            (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v4»],Con (SOME (Short «Infer_tuvar»)) [Var (Short «v4»)])]));
     («infer_debruijn_subst_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «infer_debruijn_subst»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «infer_debruijn_subst_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «infer_debruijn_subst_list» -/
def infer_debruijn_subst_list_v : v :=
  Recclosure (merge_env inferProg_env_27 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_debruijn_subst"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))),
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v5")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_el"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v5")))])
                  (Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                    [Let (some (implode (lit "k")))
                        (App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v5")))]])
                        (If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])),
              (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_debruijn_subst_list"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                  [Ident («namespace».Short (implode (lit "v4")))])])),
      (implode (lit "infer_debruijn_subst_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_debruijn_subst"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_debruijn_subst_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "infer_debruijn_subst_list"))

/- HOL4: infer_debruijn_subst_v =
  Recclosure (merge_env inferProg_env_27 (merge_env parserProg_env_132 init_env))
    [(«infer_debruijn_subst»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
             If
               (App (Test (Compare Lt) IntT)
                  [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)]])
               (App Opapp [App Opapp [Var (Short «list_el»); Var (Short «v1»)]; Var (Short «v5»)])
               (Con (SOME (Short «Infer_tvar_db»))
                  [Let (SOME «k»)
                     (App (Arith Sub IntT)
                        [Var (Short «v1»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v5»)]])
                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                        (Var (Short «k»)))]));
            (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v3»; Pvar «v2»],
             Con (SOME (Short «Infer_tapp»))
               [App Opapp [App Opapp [Var (Short «infer_debruijn_subst_list»); Var (Short «v5»)]; Var (Short «v3»)];
                Var (Short «v2»)]);
            (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v4»],Con (SOME (Short «Infer_tuvar»)) [Var (Short «v4»)])]));
     («infer_debruijn_subst_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «infer_debruijn_subst»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «infer_debruijn_subst_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «infer_debruijn_subst» -/
def infer_debruijn_subst_v : v :=
  Recclosure (merge_env inferProg_env_27 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_debruijn_subst"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))),
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                          Ident («namespace».Short (implode (lit "v5")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_el"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v5")))])
                  (Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                    [Let (some (implode (lit "k")))
                        (App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v1"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List"))
                                    («namespace».Short (implode (lit "length")))),
                                Ident («namespace».Short (implode (lit "v5")))]])
                        (If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])),
              (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_debruijn_subst_list"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                  [Ident («namespace».Short (implode (lit "v4")))])])),
      (implode (lit "infer_debruijn_subst_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_debruijn_subst"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_debruijn_subst_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "infer_debruijn_subst"))

/- HOL4: inferProg_env_28 =
  write «infer_debruijn_subst» infer_debruijn_subst_v
    (write «infer_debruijn_subst_list» infer_debruijn_subst_list_v inferProg_env_27) -/
def inferProg_env_28 : sem_env v :=
  write (implode (lit "infer_debruijn_subst")) infer_debruijn_subst_v
    (write (implode (lit "infer_debruijn_subst_list")) infer_debruijn_subst_list_v inferProg_env_27)

/- HOL4: generalise_list_v =
  Recclosure (merge_env inferProg_env_28 (merge_env parserProg_env_132 init_env))
    [(«generalise»,«v11»,
      Fun «v12»
        (Fun «v13»
           (Fun «v14»
              (Mat (Var (Short «v14»))
                 [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
                   Con NONE
                     [Lit (IntLit 0);
                      Con NONE [Var (Short «v13»); Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v1»)]]]);
                  (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v8»; Pvar «v7»],
                   Let (SOME «v6»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «generalise_list»); Var (Short «v11»)]; Var (Short «v12»)];
                            Var (Short «v13»)]; Var (Short «v8»)])
                     (Mat (Var (Short «v6»))
                        [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                          Mat (Var (Short «v4»))
                            [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                              Con NONE
                                [Var (Short «v5»);
                                 Con NONE
                                   [Var (Short «v3»);
                                    Con (SOME (Short «Infer_tapp»)) [Var (Short «v2»); Var (Short «v7»)]]])])]));
                  (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v10»],
                   Mat (App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v13»)]; Var (Short «v10»)])
                     [(Pcon (SOME (Short «None»)) [],
                       If (App (Test (Compare Leq) IntT) [Var (Short «v11»); Var (Short «v10»)])
                         (Con NONE
                            [Lit (IntLit 1);
                             Con NONE
                               [App Opapp
                                  [App Opapp [Var (Short «fupdate_2»); Var (Short «v13»)];
                                   Con NONE [Var (Short «v10»); Var (Short «v12»)]];
                                Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v12»)]]])
                         (Con NONE
                            [Lit (IntLit 0);
                             Con NONE [Var (Short «v13»); Con (SOME (Short «Infer_tuvar»)) [Var (Short «v10»)]]]));
                      (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                       Con NONE
                         [Lit (IntLit 0);
                          Con NONE [Var (Short «v13»); Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v9»)]]])])]))));
     («generalise_list»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Fun «v16»
              (Mat (Var (Short «v16»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE [Lit (IntLit 0); Con NONE [Var (Short «v15»); Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                   Let (SOME «v10»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «generalise»); Var (Short «v13»)]; Var (Short «v14»)];
                            Var (Short «v15»)]; Var (Short «v12»)])
                     (Mat (Var (Short «v10»))
                        [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                          Mat (Var (Short «v8»))
                            [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                              Let (SOME «v5»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «generalise_list»); Var (Short «v13»)];
                                          App (Arith Add IntT) [Var (Short «v9»); Var (Short «v14»)]]; Var (Short «v7»)];
                                    Var (Short «v11»)])
                                (Mat (Var (Short «v5»))
                                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                     Mat (Var (Short «v3»))
                                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                         Con NONE
                                           [App (Arith Add IntT) [Var (Short «v9»); Var (Short «v4»)];
                                            Con NONE
                                              [Var (Short «v2»);
                                               Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v1»)]]])])]))])]))]))))]
    «generalise_list» -/
def generalise_list_v : v :=
  Recclosure (merge_env inferProg_env_28 (merge_env parserProg_env_132 init_env))
    [(implode (lit "generalise"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v13"))
            (Fun (implode (lit "v14"))
              (Mat (Ident («namespace».Short (implode (lit "v14"))))
                [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Ident («namespace».Short (implode (lit "v13"))),
                            Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                              [Ident («namespace».Short (implode (lit "v1")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                    Let (some (implode (lit "v6")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "generalise_list"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          Ident («namespace».Short (implode (lit "v8")))])
                      (Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Ident («namespace».Short (implode (lit "v7")))]]])])])),
                  (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v10"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "lookup")))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          Ident («namespace».Short (implode (lit "v10")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          If
                            (App (Test (Compare Leq) IntT)
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v10")))])
                            (Con none
                              [Lit (IntLit (int_of_num 1)),
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate_2"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Ident («namespace».Short (implode (lit "v12")))]],
                                    Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                                      [Ident («namespace».Short (implode (lit "v12")))]]])
                            (Con none
                              [Lit (IntLit (int_of_num 0)),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v13"))),
                                    Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                                      [Ident («namespace».Short (implode (lit "v10")))]]])),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                          Con none
                            [Lit (IntLit (int_of_num 0)),
                              Con none
                                [Ident («namespace».Short (implode (lit "v13"))),
                                  Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                                    [Ident («namespace».Short (implode (lit "v9")))]]])])])))),
      (implode (lit "generalise_list"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v16"))
              (Mat (Ident («namespace».Short (implode (lit "v16"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Ident («namespace».Short (implode (lit "v15"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    Let (some (implode (lit "v10")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "generalise"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          Ident («namespace».Short (implode (lit "v12")))])
                      (Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Let (some (implode (lit "v5")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "generalise_list"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v9"))),
                                                    Ident («namespace».Short (implode (lit "v14")))]],
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v11")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v9"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v6"))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "v1")))]]])])]))])]))]))))]
    (implode (lit "generalise_list"))

/- HOL4: generalise_v =
  Recclosure (merge_env inferProg_env_28 (merge_env parserProg_env_132 init_env))
    [(«generalise»,«v11»,
      Fun «v12»
        (Fun «v13»
           (Fun «v14»
              (Mat (Var (Short «v14»))
                 [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
                   Con NONE
                     [Lit (IntLit 0);
                      Con NONE [Var (Short «v13»); Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v1»)]]]);
                  (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v8»; Pvar «v7»],
                   Let (SOME «v6»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «generalise_list»); Var (Short «v11»)]; Var (Short «v12»)];
                            Var (Short «v13»)]; Var (Short «v8»)])
                     (Mat (Var (Short «v6»))
                        [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                          Mat (Var (Short «v4»))
                            [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                              Con NONE
                                [Var (Short «v5»);
                                 Con NONE
                                   [Var (Short «v3»);
                                    Con (SOME (Short «Infer_tapp»)) [Var (Short «v2»); Var (Short «v7»)]]])])]));
                  (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v10»],
                   Mat (App Opapp [App Opapp [Var (Long «Map» (Short «lookup»)); Var (Short «v13»)]; Var (Short «v10»)])
                     [(Pcon (SOME (Short «None»)) [],
                       If (App (Test (Compare Leq) IntT) [Var (Short «v11»); Var (Short «v10»)])
                         (Con NONE
                            [Lit (IntLit 1);
                             Con NONE
                               [App Opapp
                                  [App Opapp [Var (Short «fupdate_2»); Var (Short «v13»)];
                                   Con NONE [Var (Short «v10»); Var (Short «v12»)]];
                                Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v12»)]]])
                         (Con NONE
                            [Lit (IntLit 0);
                             Con NONE [Var (Short «v13»); Con (SOME (Short «Infer_tuvar»)) [Var (Short «v10»)]]]));
                      (Pcon (SOME (Short «Some»)) [Pvar «v9»],
                       Con NONE
                         [Lit (IntLit 0);
                          Con NONE [Var (Short «v13»); Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v9»)]]])])]))));
     («generalise_list»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Fun «v16»
              (Mat (Var (Short «v16»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con NONE [Lit (IntLit 0); Con NONE [Var (Short «v15»); Con (SOME (Short «[]»)) []]]);
                  (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                   Let (SOME «v10»)
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «generalise»); Var (Short «v13»)]; Var (Short «v14»)];
                            Var (Short «v15»)]; Var (Short «v12»)])
                     (Mat (Var (Short «v10»))
                        [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                          Mat (Var (Short «v8»))
                            [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                              Let (SOME «v5»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «generalise_list»); Var (Short «v13»)];
                                          App (Arith Add IntT) [Var (Short «v9»); Var (Short «v14»)]]; Var (Short «v7»)];
                                    Var (Short «v11»)])
                                (Mat (Var (Short «v5»))
                                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                     Mat (Var (Short «v3»))
                                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                         Con NONE
                                           [App (Arith Add IntT) [Var (Short «v9»); Var (Short «v4»)];
                                            Con NONE
                                              [Var (Short «v2»);
                                               Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v1»)]]])])]))])]))]))))]
    «generalise» -/
def generalise_v : v :=
  Recclosure (merge_env inferProg_env_28 (merge_env parserProg_env_132 init_env))
    [(implode (lit "generalise"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Fun (implode (lit "v13"))
            (Fun (implode (lit "v14"))
              (Mat (Ident («namespace».Short (implode (lit "v14"))))
                [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Ident («namespace».Short (implode (lit "v13"))),
                            Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                              [Ident («namespace».Short (implode (lit "v1")))]]]),
                  (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                    Let (some (implode (lit "v6")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "generalise_list"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          Ident («namespace».Short (implode (lit "v8")))])
                      (Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v3"))),
                                          Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                                            [Ident («namespace».Short (implode (lit "v2"))),
                                              Ident («namespace».Short (implode (lit "v7")))]]])])])),
                  (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v10"))],
                    Mat
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "lookup")))),
                              Ident («namespace».Short (implode (lit "v13")))],
                          Ident («namespace».Short (implode (lit "v10")))])
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          If
                            (App (Test (Compare Leq) IntT)
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v10")))])
                            (Con none
                              [Lit (IntLit (int_of_num 1)),
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "fupdate_2"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Ident («namespace».Short (implode (lit "v12")))]],
                                    Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                                      [Ident («namespace».Short (implode (lit "v12")))]]])
                            (Con none
                              [Lit (IntLit (int_of_num 0)),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v13"))),
                                    Con (some («namespace».Short (implode (lit "Infer_tuvar"))))
                                      [Ident («namespace».Short (implode (lit "v10")))]]])),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v9"))],
                          Con none
                            [Lit (IntLit (int_of_num 0)),
                              Con none
                                [Ident («namespace».Short (implode (lit "v13"))),
                                  Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                                    [Ident («namespace».Short (implode (lit "v9")))]]])])])))),
      (implode (lit "generalise_list"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Fun (implode (lit "v16"))
              (Mat (Ident («namespace».Short (implode (lit "v16"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Lit (IntLit (int_of_num 0)),
                        Con none
                          [Ident («namespace».Short (implode (lit "v15"))),
                            Con (some («namespace».Short (implode (lit "[]")))) []]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                    Let (some (implode (lit "v10")))
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "generalise"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v15")))],
                          Ident («namespace».Short (implode (lit "v12")))])
                      (Mat (Ident («namespace».Short (implode (lit "v10"))))
                        [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                  Let (some (implode (lit "v5")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "generalise_list"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                App (Arith ast.Add IntT)
                                                  [Ident («namespace».Short (implode (lit "v9"))),
                                                    Ident («namespace».Short (implode (lit "v14")))]],
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v11")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                          Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                Con none
                                                  [App (Arith ast.Add IntT)
                                                      [Ident («namespace».Short (implode (lit "v9"))),
                                                        Ident («namespace».Short (implode (lit "v4")))],
                                                    Con none
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Ident («namespace».Short (implode (lit "v6"))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "v1")))]]])])]))])]))]))))]
    (implode (lit "generalise"))

/- HOL4: inferProg_env_29 = write «generalise» generalise_v (write «generalise_list» generalise_list_v inferProg_env_28) -/
def inferProg_env_29 : sem_env v :=
  write (implode (lit "generalise")) generalise_v
    (write (implode (lit "generalise_list")) generalise_list_v inferProg_env_28)

/- HOL4: infer_type_subst_list_v =
  Recclosure (merge_env inferProg_env_29 (merge_env parserProg_env_132 init_env))
    [(«infer_type_subst»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «Tvar»)) [Pvar «v2»],
             Mat (App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v6»)]; Var (Short «v2»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Infer_tvar_db»)) [Lit (IntLit 0)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]);
            (Pcon (SOME (Short «Tvar_db»)) [Pvar «v3»],Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v3»)]);
            (Pcon (SOME (Short «Tapp»)) [Pvar «v5»; Pvar «v4»],
             Con (SOME (Short «Infer_tapp»))
               [App Opapp [App Opapp [Var (Short «infer_type_subst_list»); Var (Short «v6»)]; Var (Short «v5»)];
                Var (Short «v4»)])]));
     («infer_type_subst_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «infer_type_subst»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «infer_type_subst_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «infer_type_subst_list» -/
def infer_type_subst_list_v : v :=
  Recclosure (merge_env inferProg_env_29 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_type_subst"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "Tvar")))) [Pvar (implode (lit "v2"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      Ident («namespace».Short (implode (lit "v1"))))]),
              (Pcon (some («namespace».Short (implode (lit "Tvar_db")))) [Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                  [Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "Tapp"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_type_subst_list"))),
                            Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v5")))],
                    Ident («namespace».Short (implode (lit "v4")))])])),
      (implode (lit "infer_type_subst_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_type_subst"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_type_subst_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "infer_type_subst_list"))

/- HOL4: infer_type_subst_v =
  Recclosure (merge_env inferProg_env_29 (merge_env parserProg_env_132 init_env))
    [(«infer_type_subst»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «Tvar»)) [Pvar «v2»],
             Mat (App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v6»)]; Var (Short «v2»)])
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «Infer_tvar_db»)) [Lit (IntLit 0)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]);
            (Pcon (SOME (Short «Tvar_db»)) [Pvar «v3»],Con (SOME (Short «Infer_tvar_db»)) [Var (Short «v3»)]);
            (Pcon (SOME (Short «Tapp»)) [Pvar «v5»; Pvar «v4»],
             Con (SOME (Short «Infer_tapp»))
               [App Opapp [App Opapp [Var (Short «infer_type_subst_list»); Var (Short «v6»)]; Var (Short «v5»)];
                Var (Short «v4»)])]));
     («infer_type_subst_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «infer_type_subst»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «infer_type_subst_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «infer_type_subst» -/
def infer_type_subst_v : v :=
  Recclosure (merge_env inferProg_env_29 (merge_env parserProg_env_132 init_env))
    [(implode (lit "infer_type_subst"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "Tvar")))) [Pvar (implode (lit "v2"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Lit (IntLit (int_of_num 0))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      Ident («namespace».Short (implode (lit "v1"))))]),
              (Pcon (some («namespace».Short (implode (lit "Tvar_db")))) [Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "Infer_tvar_db"))))
                  [Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "Tapp"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_type_subst_list"))),
                            Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v5")))],
                    Ident («namespace».Short (implode (lit "v4")))])])),
      (implode (lit "infer_type_subst_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_type_subst"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "infer_type_subst_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "infer_type_subst"))

/- HOL4: inferProg_env_30 =
  write «infer_type_subst» infer_type_subst_v
    (write «infer_type_subst_list» infer_type_subst_list_v inferProg_env_29) -/
def inferProg_env_30 : sem_env v :=
  write (implode (lit "infer_type_subst")) infer_type_subst_v
    (write (implode (lit "infer_type_subst_list")) infer_type_subst_list_v inferProg_env_29)

/- HOL4: apply_subst_v =
  Closure (merge_env inferProg_env_30 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Mat (Con (SOME (Short «M_success»)) [Var (Short «v4»)])
          [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
            Con NONE
              [Con (SOME (Short «M_success»))
                 [App Opapp
                    [App Opapp
                       [Var (Short «t_walkstar»);
                        App Opapp [Var (Short «recordtypeinfer_stseldefsubst»); Var (Short «v1»)]]; Var (Short «v3»)]];
               Var (Short «v4»)]);
           (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
            Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v2»)]; Var (Short «v4»)])])) -/
def apply_subst_v : v :=
  Closure (merge_env inferProg_env_30 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Con (some («namespace».Short (implode (lit "M_success")))) [Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v1"))],
            Con none
              [Con (some («namespace».Short (implode (lit "M_success"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "t_walkstar"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefsubst"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        Ident («namespace».Short (implode (lit "v3")))]],
                Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v2"))],
            Con none
              [Con (some («namespace».Short (implode (lit "M_failure"))))
                  [Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v4")))])]))

/- HOL4: inferProg_env_31 = write «apply_subst» apply_subst_v inferProg_env_30 -/
def inferProg_env_31 : sem_env v := write (implode (lit "apply_subst")) apply_subst_v inferProg_env_30

/- HOL4: apply_subst_list_v =
  Closure (merge_env inferProg_env_31 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Mat (Con (SOME (Short «M_success»)) [Var (Short «v4»)])
          [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
            Con NONE
              [Con (SOME (Short «M_success»))
                 [App Opapp
                    [App Opapp
                       [Var (Long «List» (Short «map»));
                        App Opapp
                          [Var (Short «t_walkstar»);
                           App Opapp [Var (Short «recordtypeinfer_stseldefsubst»); Var (Short «v1»)]]];
                     Var (Short «v3»)]]; Var (Short «v4»)]);
           (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
            Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v2»)]; Var (Short «v4»)])])) -/
def apply_subst_list_v : v :=
  Closure (merge_env inferProg_env_31 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Con (some («namespace».Short (implode (lit "M_success")))) [Ident («namespace».Short (implode (lit "v4")))])
        [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v1"))],
            Con none
              [Con (some («namespace».Short (implode (lit "M_success"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "t_walkstar"))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefsubst"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]],
                        Ident («namespace».Short (implode (lit "v3")))]],
                Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v2"))],
            Con none
              [Con (some («namespace».Short (implode (lit "M_failure"))))
                  [Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v4")))])]))

/- HOL4: inferProg_env_32 = write «apply_subst_list» apply_subst_list_v inferProg_env_31 -/
def inferProg_env_32 : sem_env v :=
  write (implode (lit "apply_subst_list")) apply_subst_list_v inferProg_env_31

/- HOL4: get_tyname_v =
  Recclosure (merge_env inferProg_env_32 (merge_env parserProg_env_132 init_env))
    [(«get_tyname»,«v18»,
      Fun «v19»
        (Mat (Var (Short «v19»))
           [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v17»; Pvar «v16»],
             Mat (Var (Short «v17»))
               [(Pcon (SOME (Short «[]»)) [],
                 Mat (Var (Short «v16»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                     Mat (Var (Short «v5»))
                       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                         Mat (App Opapp [App Opapp [Var (Short «get_tyname»); Var (Short «v18»)]; Var (Short «v2»)])
                           [(Pcon (SOME (Short «None»)) [],
                             App Opapp
                               [App Opapp [Var (Short «get_tyname»); Var (Short «v18»)];
                                Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                                  [Con (SOME (Short «[]»)) []; Var (Short «v4»)]]);
                            (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                             Con (SOME (Short «Some»))
                               [App Opapp
                                  [App Opapp
                                     [Var (Long «String» (Short «strcat»));
                                      App Opapp
                                        [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v3»)];
                                         Lit (StrLit «.»)]]; Var (Short «v1»)]])])])]);
                (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                 Mat (Var (Short «v15»))
                   [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                     Mat (Var (Short «v12»))
                       [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                         If
                           (Mat (Var (Short «v10»))
                              [(Pcon (SOME (Short «Tvar»)) [Pvar «v6»],
                                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                               (Pcon (SOME (Short «Tvar_db»)) [Pvar «v7»],
                                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                               (Pcon (SOME (Short «Tapp»)) [Pvar «v9»; Pvar «v8»],
                                App (Test Equal IntT) [Var (Short «v8»); Var (Short «v18»)])])
                           (Con (SOME (Short «Some»)) [Var (Short «v13»)])
                           (App Opapp
                              [App Opapp [Var (Short «get_tyname»); Var (Short «v18»)];
                               Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Var (Short «v14»); Var (Short «v16»)]]))])])])]))]
    «get_tyname» -/
def get_tyname_v : v :=
  Recclosure (merge_env inferProg_env_32 (merge_env parserProg_env_132 init_env))
    [(implode (lit "get_tyname"), implode (lit "v18"),
        Fun (implode (lit "v19"))
          (Mat (Ident («namespace».Short (implode (lit "v19"))))
            [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Mat (Ident («namespace».Short (implode (lit "v16"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                            Mat (Ident («namespace».Short (implode (lit "v5"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "get_tyname"))),
                                            Ident («namespace».Short (implode (lit "v18")))],
                                        Ident («namespace».Short (implode (lit "v2")))])
                                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "get_tyname"))),
                                                Ident («namespace».Short (implode (lit "v18")))],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Bind_1")))))
                                              [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                Ident («namespace».Short (implode (lit "v4")))]]),
                                      (Pcon (some («namespace».Short (implode (lit "Some"))))
                                          [Pvar (implode (lit "v1"))],
                                        Con (some («namespace».Short (implode (lit "Some"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "String"))
                                                        («namespace».Short (implode (lit "strcat")))),
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "String"))
                                                                («namespace».Short (implode (lit "strcat")))),
                                                            Ident («namespace».Short (implode (lit "v3")))],
                                                        Lit (StrLit (implode (lit ".")))]],
                                                Ident («namespace».Short (implode (lit "v1")))]])])])]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                        [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                            Mat (Ident («namespace».Short (implode (lit "v12"))))
                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                  If
                                    (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                      [(Pcon (some («namespace».Short (implode (lit "Tvar"))))
                                            [Pvar (implode (lit "v6"))],
                                          App (Test (Compare Lt) IntT)
                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                                        (Pcon (some («namespace».Short (implode (lit "Tvar_db"))))
                                            [Pvar (implode (lit "v7"))],
                                          App (Test (Compare Lt) IntT)
                                            [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                                        (Pcon (some («namespace».Short (implode (lit "Tapp"))))
                                            [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                          App (Test ast.Equal IntT)
                                            [Ident («namespace».Short (implode (lit "v8"))),
                                              Ident («namespace».Short (implode (lit "v18")))])])
                                    (Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v13")))])
                                    (App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "get_tyname"))),
                                            Ident («namespace».Short (implode (lit "v18")))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Bind_1")))))
                                          [Ident («namespace».Short (implode (lit "v14"))),
                                            Ident («namespace».Short (implode (lit "v16")))]]))])])])]))]
    (implode (lit "get_tyname"))

/- HOL4: inferProg_env_33 = write «get_tyname» get_tyname_v inferProg_env_32 -/
def inferProg_env_33 : sem_env v := write (implode (lit "get_tyname")) get_tyname_v inferProg_env_32

/- HOL4: ty_var_name_v =
  Closure (merge_env inferProg_env_33 (merge_env parserProg_env_132 init_env)) «v1»
    (App Strcat
       [Con (SOME (Short «::»))
          [Lit (StrLit «'»);
           Con (SOME (Short «::»))
             [If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 28)])
                (App Opapp
                   [Var (Long «String» (Short «str»));
                    App (FromTo IntT CharT)
                      [App (Arith Add IntT) [Var (Short «v1»); App (FromTo CharT IntT) [Lit (Char #"a")]]]])
                (App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]); Con (SOME (Short «[]»)) []]]]) -/
def ty_var_name_v : v :=
  Closure (merge_env inferProg_env_33 (merge_env parserProg_env_132 init_env)) (implode (lit "v1"))
    (App Strcat
      [Con (some («namespace».Short (implode (lit "::"))))
          [Lit (StrLit (implode (lit "'"))),
            Con (some («namespace».Short (implode (lit "::"))))
              [If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 28))])
                  (App Opapp
                    [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "str")))),
                      App (FromTo IntT CharT)
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v1"))),
                              App (FromTo CharT IntT) [Lit (ast.Char (CHR 97))]]]])
                  (App Opapp
                    [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                      Ident («namespace».Short (implode (lit "v1")))]),
                Con (some («namespace».Short (implode (lit "[]")))) []]]])

/- HOL4: inferProg_env_34 = write «ty_var_name» ty_var_name_v inferProg_env_33 -/
def inferProg_env_34 : sem_env v := write (implode (lit "ty_var_name")) ty_var_name_v inferProg_env_33

/- HOL4: commas_1_v =
  Recclosure (merge_env inferProg_env_34 (merge_env parserProg_env_132 init_env))
    [(«commas_1»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v3»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 Con (SOME (Short «::»))
                   [Var (Short «v4»);
                    Con (SOME (Short «::»))
                      [Var (Short «v5»);
                       App Opapp
                         [App Opapp [Var (Short «commas_1»); Var (Short «v5»)];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]]])])]))] «commas_1» -/
def commas_1_v : v :=
  Recclosure (merge_env inferProg_env_34 (merge_env parserProg_env_132 init_env))
    [(implode (lit "commas_1"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "commas_1"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]]])])]))]
    (implode (lit "commas_1"))

/- HOL4: inferProg_env_35 = write «commas_1» commas_1_v inferProg_env_34 -/
def inferProg_env_35 : sem_env v := write (implode (lit "commas_1")) commas_1_v inferProg_env_34

/- HOL4: add_parens_v =
  Closure (merge_env inferProg_env_35 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v1»)])
              (App Strcat
                 [Con (SOME (Short «::»))
                    [Lit (StrLit «(»);
                     Con (SOME (Short «::»))
                       [Var (Short «v2»); Con (SOME (Short «::»)) [Lit (StrLit «)»); Con (SOME (Short «[]»)) []]]]])
              (Var (Short «v2»)))])) -/
def add_parens_v : v :=
  Closure (merge_env inferProg_env_35 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            If
              (App (Test (Compare Lt) IntT)
                [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))])
              (App Strcat
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Lit (StrLit (implode (lit "("))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (StrLit (implode (lit ")"))),
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Ident («namespace».Short (implode (lit "v2")))))]))

/- HOL4: inferProg_env_36 = write «add_parens» add_parens_v inferProg_env_35 -/
def inferProg_env_36 : sem_env v := write (implode (lit "add_parens")) add_parens_v inferProg_env_35

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tfn_num_v : v := (HOL.Aux.specPick fun x => NUM Tfn_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_36 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 4))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 4))) → refs' = [])).val

/- HOL4: inferProg_env_37 = write «tfn_num» tfn_num_v inferProg_env_36 -/
def inferProg_env_37 : sem_env v := write (implode (lit "tfn_num")) tfn_num_v inferProg_env_36

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def ttup_num_v : v := (HOL.Aux.specPick fun x => NUM Ttup_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_37 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 9))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 9))) → refs' = [])).val

/- HOL4: inferProg_env_38 = write «ttup_num» ttup_num_v inferProg_env_37 -/
def inferProg_env_38 : sem_env v := write (implode (lit "ttup_num")) ttup_num_v inferProg_env_37

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tarray_num_v : v := (HOL.Aux.specPick fun x => NUM Tarray_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_38 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: inferProg_env_39 = write «tarray_num» tarray_num_v inferProg_env_38 -/
def inferProg_env_39 : sem_env v := write (implode (lit "tarray_num")) tarray_num_v inferProg_env_38

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tbool_num_v : v := (HOL.Aux.specPick fun x => NUM Tbool_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_39 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 1))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 1))) → refs' = [])).val

/- HOL4: inferProg_env_40 = write «tbool_num» tbool_num_v inferProg_env_39 -/
def inferProg_env_40 : sem_env v := write (implode (lit "tbool_num")) tbool_num_v inferProg_env_39

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tchar_num_v : v := (HOL.Aux.specPick fun x => NUM Tchar_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_40 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 2))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 2))) → refs' = [])).val

/- HOL4: inferProg_env_41 = write «tchar_num» tchar_num_v inferProg_env_40 -/
def inferProg_env_41 : sem_env v := write (implode (lit "tchar_num")) tchar_num_v inferProg_env_40

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def texn_num_v : v := (HOL.Aux.specPick fun x => NUM Texn_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_41 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 3))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 3))) → refs' = [])).val

/- HOL4: inferProg_env_42 = write «texn_num» texn_num_v inferProg_env_41 -/
def inferProg_env_42 : sem_env v := write (implode (lit "texn_num")) texn_num_v inferProg_env_41

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tint_num_v : v := (HOL.Aux.specPick fun x => NUM Tint_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_42 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 5))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 5))) → refs' = [])).val

/- HOL4: inferProg_env_43 = write «tint_num» tint_num_v inferProg_env_42 -/
def inferProg_env_43 : sem_env v := write (implode (lit "tint_num")) tint_num_v inferProg_env_42

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tlist_num_v : v := (HOL.Aux.specPick fun x => NUM Tlist_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_43 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 6))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 6))) → refs' = [])).val

/- HOL4: inferProg_env_44 = write «tlist_num» tlist_num_v inferProg_env_43 -/
def inferProg_env_44 : sem_env v := write (implode (lit "tlist_num")) tlist_num_v inferProg_env_43

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tref_num_v : v := (HOL.Aux.specPick fun x => NUM Tref_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_44 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 7))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 7))) → refs' = [])).val

/- HOL4: inferProg_env_45 = write «tref_num» tref_num_v inferProg_env_44 -/
def inferProg_env_45 : sem_env v := write (implode (lit "tref_num")) tref_num_v inferProg_env_44

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tstring_num_v : v := (HOL.Aux.specPick fun x => NUM Tstring_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_45 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 8))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 8))) → refs' = [])).val

/- HOL4: inferProg_env_46 = write «tstring_num» tstring_num_v inferProg_env_45 -/
def inferProg_env_46 : sem_env v := write (implode (lit "tstring_num")) tstring_num_v inferProg_env_45

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tvector_num_v : v := (HOL.Aux.specPick fun x => NUM Tvector_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_46 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 10))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 10))) → refs' = [])).val

/- HOL4: inferProg_env_47 = write «tvector_num» tvector_num_v inferProg_env_46 -/
def inferProg_env_47 : sem_env v := write (implode (lit "tvector_num")) tvector_num_v inferProg_env_46

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tword64_num_v : v := (HOL.Aux.specPick fun x => NUM Tword64_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_47 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 11))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 11))) → refs' = [])).val

/- HOL4: inferProg_env_48 = write «tword64_num» tword64_num_v inferProg_env_47 -/
def inferProg_env_48 : sem_env v := write (implode (lit "tword64_num")) tword64_num_v inferProg_env_47

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tword8_num_v : v := (HOL.Aux.specPick fun x => NUM Tword8_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_48 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 12))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 12))) → refs' = [])).val

/- HOL4: inferProg_env_49 = write «tword8_num» tword8_num_v inferProg_env_48 -/
def inferProg_env_49 : sem_env v := write (implode (lit "tword8_num")) tword8_num_v inferProg_env_48

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tword8array_num_v : v := (HOL.Aux.specPick fun x => NUM Tword8array_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_49 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 13))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 13))) → refs' = [])).val

/- HOL4: inferProg_env_50 = write «tword8array_num» tword8array_num_v inferProg_env_49 -/
def inferProg_env_50 : sem_env v := write (implode (lit "tword8array_num")) tword8array_num_v inferProg_env_49

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def tdouble_num_v : v := (HOL.Aux.specPick fun x => NUM Tdouble_num x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env inferProg_env_50 (merge_env parserProg_env_132 init_env))
          (Lit (IntLit (int_of_num 14))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (Lit (IntLit (int_of_num 14))) → refs' = [])).val

/- HOL4: inferProg_env_51 = write «tdouble_num» tdouble_num_v inferProg_env_50 -/
def inferProg_env_51 : sem_env v := write (implode (lit "tdouble_num")) tdouble_num_v inferProg_env_50

/- HOL4: type_ident_to_string_v =
  Closure (merge_env inferProg_env_51 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v2»
       (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tarray_num»)]) (Lit (StrLit «Array.array»))
          (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tbool_num»)]) (Lit (StrLit «bool»))
             (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tchar_num»)]) (Lit (StrLit «char»))
                (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «texn_num»)]) (Lit (StrLit «exn»))
                   (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tint_num»)]) (Lit (StrLit «int»))
                      (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tlist_num»)]) (Lit (StrLit «list»))
                         (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tref_num»)]) (Lit (StrLit «ref»))
                            (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tstring_num»)])
                               (Lit (StrLit «string»))
                               (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tvector_num»)])
                                  (Lit (StrLit «Vector.vector»))
                                  (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tword64_num»)])
                                     (Lit (StrLit «Word64.word»))
                                     (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tword8_num»)])
                                        (Lit (StrLit «Word8.word»))
                                        (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tword8array_num»)])
                                           (Lit (StrLit «byte_array»))
                                           (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «tdouble_num»)])
                                              (Lit (StrLit «Double.double»))
                                              (Mat
                                                 (App Opapp
                                                    [App Opapp [Var (Short «get_tyname»); Var (Short «v2»)];
                                                     Var (Short «v3»)])
                                                 [(Pcon (SOME (Short «None»)) [],
                                                   App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v2»)]);
                                                  (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]))))))))))))))) -/
def type_ident_to_string_v : v :=
  Closure (merge_env inferProg_env_51 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (If
        (App (Test ast.Equal IntT)
          [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "tarray_num")))])
        (Lit (StrLit (implode (lit "Array.array"))))
        (If
          (App (Test ast.Equal IntT)
            [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "tbool_num")))])
          (Lit (StrLit (implode (lit "bool"))))
          (If
            (App (Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "tchar_num")))])
            (Lit (StrLit (implode (lit "char"))))
            (If
              (App (Test ast.Equal IntT)
                [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "texn_num")))])
              (Lit (StrLit (implode (lit "exn"))))
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))),
                    Ident («namespace».Short (implode (lit "tint_num")))])
                (Lit (StrLit (implode (lit "int"))))
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Ident («namespace».Short (implode (lit "tlist_num")))])
                  (Lit (StrLit (implode (lit "list"))))
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "tref_num")))])
                    (Lit (StrLit (implode (lit "ref"))))
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "tstring_num")))])
                      (Lit (StrLit (implode (lit "string"))))
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "tvector_num")))])
                        (Lit (StrLit (implode (lit "Vector.vector"))))
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "tword64_num")))])
                          (Lit (StrLit (implode (lit "Word64.word"))))
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "tword8_num")))])
                            (Lit (StrLit (implode (lit "Word8.word"))))
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "tword8array_num")))])
                              (Lit (StrLit (implode (lit "byte_array"))))
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "tdouble_num")))])
                                (Lit (StrLit (implode (lit "Double.double"))))
                                (Mat
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "get_tyname"))),
                                          Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v3")))])
                                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                      App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "Int"))
                                              («namespace».Short (implode (lit "toString")))),
                                          Ident («namespace».Short (implode (lit "v2")))]),
                                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                                      Ident («namespace».Short (implode (lit "v1"))))])))))))))))))))

/- HOL4: inferProg_env_52 = write «type_ident_to_string» type_ident_to_string_v inferProg_env_51 -/
def inferProg_env_52 : sem_env v :=
  write (implode (lit "type_ident_to_string")) type_ident_to_string_v inferProg_env_51

/- HOL4: inf_type_to_string_rec_list_v =
  Recclosure (merge_env inferProg_env_52 (merge_env parserProg_env_132 init_env))
    [(«inf_type_to_string_rec»,«v19»,
      Fun «v20»
        (Mat (Var (Short «v20»))
           [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [App Opapp [Var (Short «ty_var_name»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]];
                Lit (IntLit 0)]);
            (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v17»; Pvar «v16»],
             If (App (Test Equal IntT) [Var (Short «v16»); Var (Short «tfn_num»)])
               (Mat (Var (Short «v17»))
                  [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                    Mat (Var (Short «v6»))
                      [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                        Mat (Var (Short «v4»))
                          [(Pcon (SOME (Short «[]»)) [],
                            Con NONE
                              [App Strcat
                                 [Con (SOME (Short «::»))
                                    [App Opapp
                                       [App Opapp [Var (Short «add_parens»); Lit (IntLit 2)];
                                        App Opapp
                                          [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)];
                                           Var (Short «v7»)]];
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit « -> »);
                                        Con (SOME (Short «::»))
                                          [App Opapp
                                             [App Opapp [Var (Short «add_parens»); Lit (IntLit 3)];
                                              App Opapp
                                                [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)];
                                                 Var (Short «v5»)]]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 3)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                            Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)])])])])
               (If (App (Test Equal IntT) [Var (Short «v16»); Var (Short «ttup_num»)])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «unit»); Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                       Mat (Var (Short «v10»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)]; Var (Short «v11»)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                           Con NONE
                             [App Strcat
                                [App Opapp
                                   [App Opapp [Var (Short «commas_1»); Lit (StrLit « * »)];
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «map»));
                                          App Opapp [Var (Short «add_parens»); Lit (IntLit 1)]];
                                       App Opapp
                                         [App Opapp [Var (Short «inf_type_to_string_rec_list»); Var (Short «v19»)];
                                          Var (Short «v17»)]]]]; Lit (IntLit 2)])])])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con NONE
                         [App Opapp
                            [App Opapp [Var (Short «type_ident_to_string»); Var (Short «v19»)]; Var (Short «v16»)];
                          Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                       Mat (Var (Short «v14»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Con NONE
                             [App Strcat
                                [Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp [Var (Short «add_parens»); Lit (IntLit 1)];
                                       App Opapp
                                         [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)];
                                          Var (Short «v15»)]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit « »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «type_ident_to_string»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                           Con NONE
                             [App Strcat
                                [App ListAppend
                                   [App ListAppend
                                      [Con (SOME (Short «::»)) [Lit (StrLit «(»); Con (SOME (Short «[]»)) []];
                                       App Opapp
                                         [App Opapp [Var (Short «commas_1»); Lit (StrLit «, »)];
                                          App Opapp
                                            [App Opapp
                                               [Var (Long «List» (Short «map»));
                                                App Opapp [Var (Short «add_parens»); Lit (IntLit 5)]];
                                             App Opapp
                                               [App Opapp [Var (Short «inf_type_to_string_rec_list»); Var (Short «v19»)];
                                                Var (Short «v17»)]]]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit «) »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «type_ident_to_string»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)])])])));
            (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v18»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [Lit (StrLit «_»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v18»)]; Con (SOME (Short «[]»)) []]]];
                Lit (IntLit 0)])]));
     («inf_type_to_string_rec_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «inf_type_to_string_rec_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «inf_type_to_string_rec_list» -/
def inf_type_to_string_rec_list_v : v :=
  Recclosure (merge_env inferProg_env_52 (merge_env parserProg_env_132 init_env))
    [(implode (lit "inf_type_to_string_rec"), implode (lit "v19"),
        Fun (implode (lit "v20"))
          (Mat (Ident («namespace».Short (implode (lit "v20"))))
            [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "ty_var_name"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v16"))),
                      Ident («namespace».Short (implode (lit "tfn_num")))])
                  (Mat (Ident («namespace».Short (implode (lit "v17"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none [Lit (StrLit (implode (lit "<bad function type>"))), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                        Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [Lit (StrLit (implode (lit "<bad function type>"))), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Mat (Ident («namespace».Short (implode (lit "v4"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con none
                                      [App Strcat
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "add_parens"))),
                                                        Lit (IntLit (int_of_num 2))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "inf_type_to_string_rec"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v7")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit " -> "))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "add_parens"))),
                                                                Lit (IntLit (int_of_num 3))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "inf_type_to_string_rec"))),
                                                                    Ident («namespace».Short (implode (lit "v19")))],
                                                                Ident («namespace».Short (implode (lit "v5")))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                        Lit (IntLit (int_of_num 3))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                    Con none
                                      [Lit (StrLit (implode (lit "<bad function type>"))),
                                        Lit (IntLit (int_of_num 0))])])])])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v16"))),
                        Ident («namespace».Short (implode (lit "ttup_num")))])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none [Lit (StrLit (implode (lit "unit"))), Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "inf_type_to_string_rec"))),
                                        Ident («namespace».Short (implode (lit "v19")))],
                                    Ident («namespace».Short (implode (lit "v11")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                Con none
                                  [App Strcat
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "commas_1"))),
                                                Lit (StrLit (implode (lit " * ")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "add_parens"))),
                                                        Lit (IntLit (int_of_num 1))]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "inf_type_to_string_rec_list"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v17")))]]]],
                                    Lit (IntLit (int_of_num 2))])])])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "type_ident_to_string"))),
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Ident («namespace».Short (implode (lit "v16")))],
                              Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                          Mat (Ident («namespace».Short (implode (lit "v14"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con none
                                  [App Strcat
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "add_parens"))),
                                                    Lit (IntLit (int_of_num 1))],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "inf_type_to_string_rec"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v15")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit " "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "type_ident_to_string"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Lit (IntLit (int_of_num 1))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                Con none
                                  [App Strcat
                                      [App ListAppend
                                          [App ListAppend
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "("))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "commas_1"))),
                                                        Lit (StrLit (implode (lit ", ")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "add_parens"))),
                                                                Lit (IntLit (int_of_num 5))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "inf_type_to_string_rec_list"))),
                                                                Ident («namespace».Short (implode (lit "v19")))],
                                                            Ident («namespace».Short (implode (lit "v17")))]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit ") "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "type_ident_to_string"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Lit (IntLit (int_of_num 1))])])]))),
              (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v18"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "_"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Lit (IntLit (int_of_num 0))])])),
      (implode (lit "inf_type_to_string_rec_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "inf_type_to_string_rec"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "inf_type_to_string_rec_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "inf_type_to_string_rec_list"))

/- HOL4: inf_type_to_string_rec_v =
  Recclosure (merge_env inferProg_env_52 (merge_env parserProg_env_132 init_env))
    [(«inf_type_to_string_rec»,«v19»,
      Fun «v20»
        (Mat (Var (Short «v20»))
           [(Pcon (SOME (Short «Infer_tvar_db»)) [Pvar «v1»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [App Opapp [Var (Short «ty_var_name»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]];
                Lit (IntLit 0)]);
            (Pcon (SOME (Short «Infer_tapp»)) [Pvar «v17»; Pvar «v16»],
             If (App (Test Equal IntT) [Var (Short «v16»); Var (Short «tfn_num»)])
               (Mat (Var (Short «v17»))
                  [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                    Mat (Var (Short «v6»))
                      [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)]);
                       (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                        Mat (Var (Short «v4»))
                          [(Pcon (SOME (Short «[]»)) [],
                            Con NONE
                              [App Strcat
                                 [Con (SOME (Short «::»))
                                    [App Opapp
                                       [App Opapp [Var (Short «add_parens»); Lit (IntLit 2)];
                                        App Opapp
                                          [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)];
                                           Var (Short «v7»)]];
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit « -> »);
                                        Con (SOME (Short «::»))
                                          [App Opapp
                                             [App Opapp [Var (Short «add_parens»); Lit (IntLit 3)];
                                              App Opapp
                                                [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)];
                                                 Var (Short «v5»)]]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 3)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                            Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)])])])])
               (If (App (Test Equal IntT) [Var (Short «v16»); Var (Short «ttup_num»)])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «unit»); Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                       Mat (Var (Short «v10»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)]; Var (Short «v11»)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                           Con NONE
                             [App Strcat
                                [App Opapp
                                   [App Opapp [Var (Short «commas_1»); Lit (StrLit « * »)];
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «map»));
                                          App Opapp [Var (Short «add_parens»); Lit (IntLit 1)]];
                                       App Opapp
                                         [App Opapp [Var (Short «inf_type_to_string_rec_list»); Var (Short «v19»)];
                                          Var (Short «v17»)]]]]; Lit (IntLit 2)])])])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con NONE
                         [App Opapp
                            [App Opapp [Var (Short «type_ident_to_string»); Var (Short «v19»)]; Var (Short «v16»)];
                          Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                       Mat (Var (Short «v14»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Con NONE
                             [App Strcat
                                [Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp [Var (Short «add_parens»); Lit (IntLit 1)];
                                       App Opapp
                                         [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v19»)];
                                          Var (Short «v15»)]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit « »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «type_ident_to_string»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                           Con NONE
                             [App Strcat
                                [App ListAppend
                                   [App ListAppend
                                      [Con (SOME (Short «::»)) [Lit (StrLit «(»); Con (SOME (Short «[]»)) []];
                                       App Opapp
                                         [App Opapp [Var (Short «commas_1»); Lit (StrLit «, »)];
                                          App Opapp
                                            [App Opapp
                                               [Var (Long «List» (Short «map»));
                                                App Opapp [Var (Short «add_parens»); Lit (IntLit 5)]];
                                             App Opapp
                                               [App Opapp [Var (Short «inf_type_to_string_rec_list»); Var (Short «v19»)];
                                                Var (Short «v17»)]]]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit «) »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «type_ident_to_string»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)])])])));
            (Pcon (SOME (Short «Infer_tuvar»)) [Pvar «v18»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [Lit (StrLit «_»);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v18»)]; Con (SOME (Short «[]»)) []]]];
                Lit (IntLit 0)])]));
     («inf_type_to_string_rec_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «inf_type_to_string_rec_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «inf_type_to_string_rec» -/
def inf_type_to_string_rec_v : v :=
  Recclosure (merge_env inferProg_env_52 (merge_env parserProg_env_132 init_env))
    [(implode (lit "inf_type_to_string_rec"), implode (lit "v19"),
        Fun (implode (lit "v20"))
          (Mat (Ident («namespace».Short (implode (lit "v20"))))
            [(Pcon (some («namespace».Short (implode (lit "Infer_tvar_db")))) [Pvar (implode (lit "v1"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "ty_var_name"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Infer_tapp"))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v16"))),
                      Ident («namespace».Short (implode (lit "tfn_num")))])
                  (Mat (Ident («namespace».Short (implode (lit "v17"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none [Lit (StrLit (implode (lit "<bad function type>"))), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                        Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con none
                                [Lit (StrLit (implode (lit "<bad function type>"))), Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Mat (Ident («namespace».Short (implode (lit "v4"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con none
                                      [App Strcat
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "add_parens"))),
                                                        Lit (IntLit (int_of_num 2))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "inf_type_to_string_rec"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v7")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit " -> "))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "add_parens"))),
                                                                Lit (IntLit (int_of_num 3))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "inf_type_to_string_rec"))),
                                                                    Ident («namespace».Short (implode (lit "v19")))],
                                                                Ident («namespace».Short (implode (lit "v5")))]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                        Lit (IntLit (int_of_num 3))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                    Con none
                                      [Lit (StrLit (implode (lit "<bad function type>"))),
                                        Lit (IntLit (int_of_num 0))])])])])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v16"))),
                        Ident («namespace».Short (implode (lit "ttup_num")))])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none [Lit (StrLit (implode (lit "unit"))), Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "inf_type_to_string_rec"))),
                                        Ident («namespace».Short (implode (lit "v19")))],
                                    Ident («namespace».Short (implode (lit "v11")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                Con none
                                  [App Strcat
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "commas_1"))),
                                                Lit (StrLit (implode (lit " * ")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "add_parens"))),
                                                        Lit (IntLit (int_of_num 1))]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "inf_type_to_string_rec_list"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v17")))]]]],
                                    Lit (IntLit (int_of_num 2))])])])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "type_ident_to_string"))),
                                      Ident («namespace».Short (implode (lit "v19")))],
                                  Ident («namespace».Short (implode (lit "v16")))],
                              Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                          Mat (Ident («namespace».Short (implode (lit "v14"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con none
                                  [App Strcat
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "add_parens"))),
                                                    Lit (IntLit (int_of_num 1))],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "inf_type_to_string_rec"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v15")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit " "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "type_ident_to_string"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Lit (IntLit (int_of_num 1))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                Con none
                                  [App Strcat
                                      [App ListAppend
                                          [App ListAppend
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit "("))),
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "commas_1"))),
                                                        Lit (StrLit (implode (lit ", ")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            App Opapp
                                                              [Ident («namespace».Short (implode (lit "add_parens"))),
                                                                Lit (IntLit (int_of_num 5))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "inf_type_to_string_rec_list"))),
                                                                Ident («namespace».Short (implode (lit "v19")))],
                                                            Ident («namespace».Short (implode (lit "v17")))]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit ") "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "type_ident_to_string"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Lit (IntLit (int_of_num 1))])])]))),
              (Pcon (some («namespace».Short (implode (lit "Infer_tuvar")))) [Pvar (implode (lit "v18"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit "_"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Lit (IntLit (int_of_num 0))])])),
      (implode (lit "inf_type_to_string_rec_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "inf_type_to_string_rec"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "inf_type_to_string_rec_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "inf_type_to_string_rec"))

/- HOL4: inferProg_env_53 =
  write «inf_type_to_string_rec» inf_type_to_string_rec_v
    (write «inf_type_to_string_rec_list» inf_type_to_string_rec_list_v inferProg_env_52) -/
def inferProg_env_53 : sem_env v :=
  write (implode (lit "inf_type_to_string_rec")) inf_type_to_string_rec_v
    (write (implode (lit "inf_type_to_string_rec_list")) inf_type_to_string_rec_list_v inferProg_env_52)

/- HOL4: inf_type_to_string_v =
  Closure (merge_env inferProg_env_53 (merge_env parserProg_env_132 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [Var (Short «fst»);
           App Opapp [App Opapp [Var (Short «inf_type_to_string_rec»); Var (Short «v2»)]; Var (Short «v1»)]])) -/
def inf_type_to_string_v : v :=
  Closure (merge_env inferProg_env_53 (merge_env parserProg_env_132 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "fst"))),
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "inf_type_to_string_rec"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: inferProg_env_54 = write «inf_type_to_string» inf_type_to_string_v inferProg_env_53 -/
def inferProg_env_54 : sem_env v :=
  write (implode (lit "inf_type_to_string")) inf_type_to_string_v inferProg_env_53

/- HOL4: ns_to_alist_v =
  Recclosure (merge_env inferProg_env_54 (merge_env parserProg_env_132 init_env))
    [(«ns_to_alist»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v13»; Pvar «v12»],
          Mat (Var (Short «v13»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v12»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                  Mat (Var (Short «v7»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      App ListAppend
                        [App Opapp
                           [App Opapp
                              [Var (Long «List» (Short «map»));
                               Fun «v3»
                                 (Mat (Var (Short «v3»))
                                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                      Con NONE
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «String» (Short «strcat»));
                                               App Opapp
                                                 [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v5»)];
                                                  Lit (StrLit «.»)]]; Var (Short «v2»)]; Var (Short «v1»)])])];
                            App Opapp [Var (Short «ns_to_alist»); Var (Short «v4»)]];
                         App Opapp
                           [Var (Short «ns_to_alist»);
                            Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                              [Con (SOME (Short «[]»)) []; Var (Short «v6»)]]])])]);
             (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
              Mat (Var (Short «v11»))
                [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                  Con (SOME (Short «::»))
                    [Con NONE [Var (Short «v9»); Var (Short «v8»)];
                     App Opapp
                       [Var (Short «ns_to_alist»);
                        Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Var (Short «v10»); Var (Short «v12»)]]])])])])]
    «ns_to_alist» -/
def ns_to_alist_v : v :=
  Recclosure (merge_env inferProg_env_54 (merge_env parserProg_env_132 init_env))
    [(implode (lit "ns_to_alist"), implode (lit "v14"),
        Mat (Ident («namespace».Short (implode (lit "v14"))))
          [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v12"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "[]")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                          Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                App ListAppend
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v3"))
                                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "String"))
                                                                    («namespace».Short (implode (lit "strcat")))),
                                                                App Opapp
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Long (implode (lit "String"))
                                                                            («namespace».Short
                                                                              (implode (lit "strcat")))),
                                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                                    Lit (StrLit (implode (lit ".")))]],
                                                            Ident («namespace».Short (implode (lit "v2")))],
                                                        Ident («namespace».Short (implode (lit "v1")))])])],
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "ns_to_alist"))),
                                            Ident («namespace».Short (implode (lit "v4")))]],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "ns_to_alist"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Bind_1")))))
                                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                                            Ident («namespace».Short (implode (lit "v6")))]]])])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                    Mat (Ident («namespace».Short (implode (lit "v11"))))
                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v9"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "ns_to_alist"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Bind_1")))))
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v12")))]]])])])])]
    (implode (lit "ns_to_alist"))

/- HOL4: inferProg_env_55 = write «ns_to_alist» ns_to_alist_v inferProg_env_54 -/
def inferProg_env_55 : sem_env v := write (implode (lit "ns_to_alist")) ns_to_alist_v inferProg_env_54

/- HOL4: inferProg_env_56 = write_cons «Recordtypeinf_env» (3,TypeStamp «Recordtypeinf_env» 181 0) inferProg_env_55 -/
def inferProg_env_56 : sem_env v :=
  write_cons (implode (lit "Recordtypeinf_env")) (3, TypeStamp (implode (lit "Recordtypeinf_env")) 181 0)
    inferProg_env_55

/- HOL4: recordtypeinf_envseldefinf_v_v =
  Closure (merge_env inferProg_env_56 (merge_env parserProg_env_132 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeinf_env»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypeinf_envseldefinf_v_v : v :=
  Closure (merge_env inferProg_env_56 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: inferProg_env_57 = write «recordtypeinf_envseldefinf_v» recordtypeinf_envseldefinf_v_v inferProg_env_56 -/
def inferProg_env_57 : sem_env v :=
  write (implode (lit "recordtypeinf_envseldefinf_v")) recordtypeinf_envseldefinf_v_v inferProg_env_56

/- HOL4: recordtypeinf_envseldefinf_c_v =
  Closure (merge_env inferProg_env_57 (merge_env parserProg_env_132 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeinf_env»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypeinf_envseldefinf_c_v : v :=
  Closure (merge_env inferProg_env_57 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: inferProg_env_58 = write «recordtypeinf_envseldefinf_c» recordtypeinf_envseldefinf_c_v inferProg_env_57 -/
def inferProg_env_58 : sem_env v :=
  write (implode (lit "recordtypeinf_envseldefinf_c")) recordtypeinf_envseldefinf_c_v inferProg_env_57

/- HOL4: recordtypeinf_envseldefinf_t_v =
  Closure (merge_env inferProg_env_58 (merge_env parserProg_env_132 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeinf_env»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeinf_envseldefinf_t_v : v :=
  Closure (merge_env inferProg_env_58 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: inferProg_env_59 = write «recordtypeinf_envseldefinf_t» recordtypeinf_envseldefinf_t_v inferProg_env_58 -/
def inferProg_env_59 : sem_env v :=
  write (implode (lit "recordtypeinf_envseldefinf_t")) recordtypeinf_envseldefinf_t_v inferProg_env_58

/- HOL4: recordtypeinf_envseldefinf_v_fupd_v =
  Closure (merge_env inferProg_env_59 (merge_env parserProg_env_132 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeinf_env»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeinf_env»))
              [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeinf_envseldefinf_v_fupd_v : v :=
  Closure (merge_env inferProg_env_59 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: inferProg_env_60 =
  write «recordtypeinf_envseldefinf_v_fupd» recordtypeinf_envseldefinf_v_fupd_v inferProg_env_59 -/
def inferProg_env_60 : sem_env v :=
  write (implode (lit "recordtypeinf_envseldefinf_v_fupd")) recordtypeinf_envseldefinf_v_fupd_v inferProg_env_59

/- HOL4: recordtypeinf_envseldefinf_c_fupd_v =
  Closure (merge_env inferProg_env_60 (merge_env parserProg_env_132 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeinf_env»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeinf_env»))
              [Var (Short «v3»); App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypeinf_envseldefinf_c_fupd_v : v :=
  Closure (merge_env inferProg_env_60 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: inferProg_env_61 =
  write «recordtypeinf_envseldefinf_c_fupd» recordtypeinf_envseldefinf_c_fupd_v inferProg_env_60 -/
def inferProg_env_61 : sem_env v :=
  write (implode (lit "recordtypeinf_envseldefinf_c_fupd")) recordtypeinf_envseldefinf_c_fupd_v inferProg_env_60

/- HOL4: recordtypeinf_envseldefinf_t_fupd_v =
  Closure (merge_env inferProg_env_61 (merge_env parserProg_env_132 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeinf_env»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeinf_env»))
              [Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v4»); Var (Short «v1»)]])])) -/
def recordtypeinf_envseldefinf_t_fupd_v : v :=
  Closure (merge_env inferProg_env_61 (merge_env parserProg_env_132 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeinf_env"))))
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: inferProg_env_62 =
  write «recordtypeinf_envseldefinf_t_fupd» recordtypeinf_envseldefinf_t_fupd_v inferProg_env_61 -/
def inferProg_env_62 : sem_env v :=
  write (implode (lit "recordtypeinf_envseldefinf_t_fupd")) recordtypeinf_envseldefinf_t_fupd_v inferProg_env_61

/- HOL4: inf_env_to_types_string_v =
  Closure (merge_env inferProg_env_62 (merge_env parserProg_env_132 init_env)) «v8»
    (Let (SOME «v7»)
       (App Opapp
          [Var (Short «ns_to_alist»);
           App Opapp [Var (Short «ns_nub»); App Opapp [Var (Short «recordtypeinf_envseldefinf_v»); Var (Short «v8»)]]])
       (Let (SOME «v1»)
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v6»
                   (Mat (Var (Short «v6»))
                      [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                        Mat (Var (Short «v4»))
                          [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                            App Strcat
                              [Con (SOME (Short «::»))
                                 [Var (Short «v5»);
                                  Con (SOME (Short «::»))
                                    [Lit (StrLit «: »);
                                     Con (SOME (Short «::»))
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «inf_type_to_string»);
                                              App Opapp [Var (Short «recordtypeinf_envseldefinf_t»); Var (Short «v8»)]];
                                           Var (Short «v2»)];
                                        Con (SOME (Short «::»)) [Lit (StrLit «\n»); Con (SOME (Short «[]»)) []]]]]])])])];
              Var (Short «v7»)]) (App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v1»)]))) -/
def inf_env_to_types_string_v : v :=
  Closure (merge_env inferProg_env_62 (merge_env parserProg_env_132 init_env)) (implode (lit "v8"))
    (Let (some (implode (lit "v7")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "ns_to_alist"))),
          App Opapp
            [Ident («namespace».Short (implode (lit "ns_nub"))),
              App Opapp
                [Ident («namespace».Short (implode (lit "recordtypeinf_envseldefinf_v"))),
                  Ident («namespace».Short (implode (lit "v8")))]]])
      (Let (some (implode (lit "v1")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                Fun (implode (lit "v6"))
                  (Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                        Mat (Ident («namespace».Short (implode (lit "v4"))))
                          [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                              App Strcat
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Lit (StrLit (implode (lit ": "))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "inf_type_to_string"))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "recordtypeinf_envseldefinf_t"))),
                                                          Ident («namespace».Short (implode (lit "v8")))]],
                                                  Ident («namespace».Short (implode (lit "v2")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Lit (StrLit (implode (lit "\n"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]]])])])],
            Ident («namespace».Short (implode (lit "v7")))])
        (App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
            Ident («namespace».Short (implode (lit "v1")))])))

/- HOL4: inferProg_env_63 = write «inf_env_to_types_string» inf_env_to_types_string_v inferProg_env_62 -/
def inferProg_env_63 : sem_env v :=
  write (implode (lit "inf_env_to_types_string")) inf_env_to_types_string_v inferProg_env_62

/- HOL4: add_constraint_v =
  Closure (merge_env inferProg_env_63 (merge_env parserProg_env_132 init_env)) «v2»
    (Fun «v3»
       (Fun «v4»
          (Fun «v5»
             (Mat
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «t_unify»);
                          App Opapp [Var (Short «recordtypeinfer_stseldefsubst»); Var (Short «v5»)]]; Var (Short «v3»)];
                    Var (Short «v4»)])
                [(Pcon (SOME (Short «None»)) [],
                  Con NONE
                    [Con (SOME (Short «M_failure»))
                       [Con NONE
                          [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v2»)];
                           App Strcat
                             [Con (SOME (Short «::»))
                                [Lit (StrLit «Type mismatch between »);
                                 Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp
                                         [Var (Short «inf_type_to_string»);
                                          App Opapp [Var (Short «recordtypeloc_err_infoseldeferr»); Var (Short «v2»)]];
                                       App Opapp
                                         [App Opapp
                                            [Var (Short «t_walkstar»);
                                             App Opapp [Var (Short «recordtypeinfer_stseldefsubst»); Var (Short «v5»)]];
                                          Var (Short «v3»)]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit « and »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «inf_type_to_string»);
                                                App Opapp
                                                  [Var (Short «recordtypeloc_err_infoseldeferr»); Var (Short «v2»)]];
                                             App Opapp
                                               [App Opapp
                                                  [Var (Short «t_walkstar»);
                                                   App Opapp
                                                     [Var (Short «recordtypeinfer_stseldefsubst»); Var (Short «v5»)]];
                                                Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]]]]]]]; Var (Short «v5»)]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  Con NONE
                    [Con (SOME (Short «M_success»)) [Con NONE []];
                     App Opapp
                       [App Opapp
                          [Var (Short «recordtypeinfer_stseldefsubst_fupd»);
                           App Opapp [Var (Short «const»); Var (Short «v1»)]]; Var (Short «v5»)]])])))) -/
def add_constraint_v : v :=
  Closure (merge_env inferProg_env_63 (merge_env parserProg_env_132 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v5"))
          (Mat
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "t_unify"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefsubst"))),
                            Ident («namespace».Short (implode (lit "v5")))]],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v4")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "M_failure"))))
                      [Con none
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            App Strcat
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Lit (StrLit (implode (lit "Type mismatch between "))),
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "inf_type_to_string"))),
                                                App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "recordtypeloc_err_infoseldeferr"))),
                                                    Ident («namespace».Short (implode (lit "v2")))]],
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "t_walkstar"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "recordtypeinfer_stseldefsubst"))),
                                                        Ident («namespace».Short (implode (lit "v5")))]],
                                                Ident («namespace».Short (implode (lit "v3")))]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Lit (StrLit (implode (lit " and "))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "inf_type_to_string"))),
                                                        App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "recordtypeloc_err_infoseldeferr"))),
                                                            Ident («namespace».Short (implode (lit "v2")))]],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "t_walkstar"))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "recordtypeinfer_stseldefsubst"))),
                                                                Ident («namespace».Short (implode (lit "v5")))]],
                                                        Ident («namespace».Short (implode (lit "v4")))]],
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]],
                    Ident («namespace».Short (implode (lit "v5")))]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                Con none
                  [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "recordtypeinfer_stseldefsubst_fupd"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "const"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        Ident («namespace».Short (implode (lit "v5")))]])]))))

/- HOL4: inferProg_env_64 = write «add_constraint» add_constraint_v inferProg_env_63 -/
def inferProg_env_64 : sem_env v := write (implode (lit "add_constraint")) add_constraint_v inferProg_env_63

/- HOL4: add_constraints_v =
  Recclosure (merge_env inferProg_env_64 (merge_env parserProg_env_132 init_env))
    [(«add_constraints»,«v16»,
      Fun «v17»
        (Fun «v18»
           (Fun «v15»
              (Mat (Var (Short «v17»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Mat (Var (Short «v18»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con NONE [Con (SOME (Short «M_success»)) [Con NONE []]; Var (Short «v15»)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                       Con NONE
                         [Con (SOME (Short «M_failure»))
                            [Con NONE
                               [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v16»)];
                                Lit (StrLit «Internal error: Bad call to add_constraints»)]]; Var (Short «v15»)])]);
                  (Pcon (SOME (Short «::»)) [Pvar «v14»; Pvar «v13»],
                   Mat (Var (Short «v18»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con NONE
                         [Con (SOME (Short «M_failure»))
                            [Con NONE
                               [App Opapp [Var (Short «recordtypeloc_err_infoseldefloc»); Var (Short «v16»)];
                                Lit (StrLit «Internal error: Bad call to add_constraints»)]]; Var (Short «v15»)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
                       Mat
                         (App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «add_constraint»); Var (Short «v16»)]; Var (Short «v14»)];
                                Var (Short «v12»)]; Var (Short «v15»)])
                         [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                           Mat (Var (Short «v10»))
                             [(Pcon (SOME (Short «M_success»)) [Pvar «v7»],
                               Mat
                                 (App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «add_constraints»); Var (Short «v16»)];
                                           Var (Short «v13»)]; Var (Short «v11»)]; Var (Short «v9»)])
                                 [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                   Mat (Var (Short «v6»))
                                     [(Pcon (SOME (Short «M_success»)) [Pvar «v3»],
                                       Con NONE [Con (SOME (Short «M_success»)) [Var (Short «v3»)]; Var (Short «v5»)]);
                                      (Pcon (SOME (Short «M_failure»)) [Pvar «v4»],
                                       Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v4»)]; Var (Short «v5»)])])]);
                              (Pcon (SOME (Short «M_failure»)) [Pvar «v8»],
                               Con NONE [Con (SOME (Short «M_failure»)) [Var (Short «v8»)]; Var (Short «v9»)])])])])]))))]
    «add_constraints» -/
def add_constraints_v : v :=
  Recclosure (merge_env inferProg_env_64 (merge_env parserProg_env_132 init_env))
    [(implode (lit "add_constraints"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Fun (implode (lit "v18"))
            (Fun (implode (lit "v15"))
              (Mat (Ident («namespace».Short (implode (lit "v17"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v18"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_success")))) [Con none []],
                              Ident («namespace».Short (implode (lit "v15")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                [Con none
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                          Ident («namespace».Short (implode (lit "v16")))],
                                      Lit (StrLit (implode (lit "Internal error: Bad call to add_constraints")))]],
                              Ident («namespace».Short (implode (lit "v15")))])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                    Mat (Ident («namespace».Short (implode (lit "v18"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "M_failure"))))
                                [Con none
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "recordtypeloc_err_infoseldefloc"))),
                                          Ident («namespace».Short (implode (lit "v16")))],
                                      Lit (StrLit (implode (lit "Internal error: Bad call to add_constraints")))]],
                              Ident («namespace».Short (implode (lit "v15")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "add_constraint"))),
                                            Ident («namespace».Short (implode (lit "v16")))],
                                        Ident («namespace».Short (implode (lit "v14")))],
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v15")))])
                            [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                Mat (Ident («namespace».Short (implode (lit "v10"))))
                                  [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                        [Pvar (implode (lit "v7"))],
                                      Mat
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "add_constraints"))),
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Ident («namespace».Short (implode (lit "v9")))])
                                        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                            Mat (Ident («namespace».Short (implode (lit "v6"))))
                                              [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                    [Pvar (implode (lit "v3"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "M_success"))))
                                                        [Ident («namespace».Short (implode (lit "v3")))],
                                                      Ident («namespace».Short (implode (lit "v5")))]),
                                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                    [Pvar (implode (lit "v4"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "M_failure"))))
                                                        [Ident («namespace».Short (implode (lit "v4")))],
                                                      Ident («namespace».Short (implode (lit "v5")))])])]),
                                    (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                        [Pvar (implode (lit "v8"))],
                                      Con none
                                        [Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v9")))])])])])]))))]
    (implode (lit "add_constraints"))

/- HOL4: inferProg_env_65 = write «add_constraints» add_constraints_v inferProg_env_64 -/
def inferProg_env_65 : sem_env v := write (implode (lit "add_constraints")) add_constraints_v inferProg_env_64

/- HOL4: supported_arith_v =
  Closure (merge_env inferProg_env_65 (merge_env parserProg_env_132 init_env)) «v2»
    (Fun «v3»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],
            If
              (App Opapp
                 [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)];
                  Con (SOME (Short «::»)) [Con (SOME (Long «Ast» (Short «Not»))) []; Con (SOME (Short «[]»)) []]])
              (Con (SOME (Short «Some»)) [Lit (IntLit 1)]) (Con (SOME (Short «None»)) []));
           (Pcon (SOME (Long «Ast» (Short «Intt»))) [],
            If
              (App Opapp
                 [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Add»))) [];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «Ast» (Short «Sub»))) [];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Ast» (Short «Mul»))) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Div_1»))) [Con (SOME (Long «Ast» (Short «Towardszero»))) []];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Div_1»)))
                                   [Con (SOME (Long «Ast» (Short «Rounddown»))) []];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «Mod»)))
                                      [Con (SOME (Long «Ast» (Short «Towardszero»))) []];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «Ast» (Short «Mod»)))
                                         [Con (SOME (Long «Ast» (Short «Rounddown»))) []]; Con (SOME (Short «[]»)) []]]]]]]]])
              (Con (SOME (Short «Some»)) [Lit (IntLit 2)]) (Con (SOME (Short «None»)) []));
           (Pcon (SOME (Long «Ast» (Short «Chart»))) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «Ast» (Short «Strt»))) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v1»],
            If
              (App Opapp
                 [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Add»))) [];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «Ast» (Short «Sub»))) [];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Ast» (Short «And»))) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Or»))) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Xor»))) [];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «Shift»))) [Con (SOME (Long «Ast» (Short «Lsl»))) []];
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «Ast» (Short «Shift»)))
                                         [Con (SOME (Long «Ast» (Short «Lsr»))) []];
                                       Con (SOME (Short «::»))
                                         [Con (SOME (Long «Ast» (Short «Shift»)))
                                            [Con (SOME (Long «Ast» (Short «Asr»))) []];
                                          Con (SOME (Short «::»))
                                            [Con (SOME (Long «Ast» (Short «Shift»)))
                                               [Con (SOME (Long «Ast» (Short «Ror»))) []]; Con (SOME (Short «[]»)) []]]]]]]]]]])
              (Con (SOME (Short «Some»)) [Lit (IntLit 2)]) (Con (SOME (Short «None»)) []));
           (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],
            If
              (App Opapp
                 [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Absolute»))) [];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «Ast» (Short «Neg»))) [];
                        Con (SOME (Short «::»)) [Con (SOME (Long «Ast» (Short «Sqrt»))) []; Con (SOME (Short «[]»)) []]]]])
              (Con (SOME (Short «Some»)) [Lit (IntLit 1)])
              (If
                 (App Opapp
                    [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «Ast» (Short «Add»))) [];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Ast» (Short «Sub»))) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Mul»))) [];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Div_1»)))
                                   [Con (SOME (Long «Ast» (Short «Towardszero»))) []];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «Div_1»)))
                                      [Con (SOME (Long «Ast» (Short «Rounddown»))) []]; Con (SOME (Short «[]»)) []]]]]]])
                 (Con (SOME (Short «Some»)) [Lit (IntLit 2)])
                 (If
                    (App Opapp
                       [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v2»)];
                        Con (SOME (Short «::»)) [Con (SOME (Long «Ast» (Short «Fma»))) []; Con (SOME (Short «[]»)) []]])
                    (Con (SOME (Short «Some»)) [Lit (IntLit 3)]) (Con (SOME (Short «None»)) []))))])) -/
def supported_arith_v : v :=
  Closure (merge_env inferProg_env_65 (merge_env parserProg_env_132 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
            If
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not"))))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []]])
              (Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Short (implode (lit "None")))) [])),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
            If
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub")))))
                            [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul")))))
                                [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Div_1")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Towardszero")))))
                                        []],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Div_1")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Rounddown")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Mod")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Towardszero")))))
                                                []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Mod")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Rounddown")))))
                                                    []],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]])
              (Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 2))])
              (Con (some («namespace».Short (implode (lit "None")))) [])),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
              [Pvar (implode (lit "v1"))],
            If
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub")))))
                            [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And")))))
                                [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or")))))
                                    [],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Xor")))))
                                        [],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Shift")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Lsl")))))
                                                []],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Shift")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Lsr")))))
                                                    []],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Shift")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Asr")))))
                                                        []],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Shift")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Ror")))))
                                                            []],
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]]]]])
              (Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 2))])
              (Con (some («namespace».Short (implode (lit "None")))) [])),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
            If
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Absolute")))))
                        [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg")))))
                            [],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sqrt")))))
                                [],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]])
              (Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 1))])
              (If
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub")))))
                              [],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Div_1")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Towardszero")))))
                                          []],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Div_1")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Rounddown")))))
                                              []],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]]])
                (Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 2))])
                (If
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fma")))))
                            [],
                          Con (some («namespace».Short (implode (lit "[]")))) []]])
                  (Con (some («namespace».Short (implode (lit "Some")))) [Lit (IntLit (int_of_num 3))])
                  (Con (some («namespace».Short (implode (lit "None")))) []))))]))

/- HOL4: inferProg_env_66 = write «supported_arith» supported_arith_v inferProg_env_65 -/
def inferProg_env_66 : sem_env v := write (implode (lit "supported_arith")) supported_arith_v inferProg_env_65

/- HOL4: t_num_of_v =
  Closure (merge_env inferProg_env_66 (merge_env parserProg_env_132 init_env)) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],Var (Short «tbool_num»));
        (Pcon (SOME (Long «Ast» (Short «Intt»))) [],Var (Short «tint_num»));
        (Pcon (SOME (Long «Ast» (Short «Chart»))) [],Var (Short «tchar_num»));
        (Pcon (SOME (Long «Ast» (Short «Strt»))) [],Var (Short «tstring_num»));
        (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v1»],
         Mat (Var (Short «v1»))
           [(Pcon (SOME (Long «Ast» (Short «W8»))) [],Var (Short «tword8_num»));
            (Pcon (SOME (Long «Ast» (Short «W64»))) [],Var (Short «tword64_num»))]);
        (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],Var (Short «tdouble_num»))]) -/
def t_num_of_v : v :=
  Closure (merge_env inferProg_env_66 (merge_env parserProg_env_132 init_env)) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
          Ident («namespace».Short (implode (lit "tbool_num")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
          Ident («namespace».Short (implode (lit "tint_num")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
          Ident («namespace».Short (implode (lit "tchar_num")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
          Ident («namespace».Short (implode (lit "tstring_num")))),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
            [Pvar (implode (lit "v1"))],
          Mat (Ident («namespace».Short (implode (lit "v1"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                Ident («namespace».Short (implode (lit "tword8_num")))),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64"))))) [],
                Ident («namespace».Short (implode (lit "tword64_num"))))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
          Ident («namespace».Short (implode (lit "tdouble_num"))))])

/- HOL4: inferProg_env_67 = write «t_num_of» t_num_of_v inferProg_env_66 -/
def inferProg_env_67 : sem_env v := write (implode (lit "t_num_of")) t_num_of_v inferProg_env_66

/- HOL4: supported_conversion_v =
  Closure (merge_env inferProg_env_67 (merge_env parserProg_env_132 init_env)) «v6»
    (Fun «v7»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Intt»))) [],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Intt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Chart»))) [],
                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Strt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v1»],
                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
           (Pcon (SOME (Long «Ast» (Short «Chart»))) [],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Intt»))) [],
                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Chart»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Strt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v2»],
                Mat (Var (Short «v2»))
                  [(Pcon (SOME (Long «Ast» (Short «W8»))) [],
                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «W64»))) [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
               (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
           (Pcon (SOME (Long «Ast» (Short «Strt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v4»],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Intt»))) [],
                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Chart»))) [],
                Mat (Var (Short «v4»))
                  [(Pcon (SOME (Long «Ast» (Short «W8»))) [],
                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «W64»))) [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
               (Pcon (SOME (Long «Ast» (Short «Strt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v3»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],
                Mat (Var (Short «v4»))
                  [(Pcon (SOME (Long «Ast» (Short «W8»))) [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «W64»))) [],
                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]);
           (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],
            Mat (Var (Short «v6»))
              [(Pcon (SOME (Long «Ast» (Short «Boolt»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Intt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Chart»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Strt»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Long «Ast» (Short «Wordt»))) [Pvar «v5»],
                Mat (Var (Short «v5»))
                  [(Pcon (SOME (Long «Ast» (Short «W8»))) [],
                    App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                   (Pcon (SOME (Long «Ast» (Short «W64»))) [],
                    App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
               (Pcon (SOME (Long «Ast» (Short «Float64t»))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])])) -/
def supported_conversion_v : v :=
  Closure (merge_env inferProg_env_67 (merge_env parserProg_env_132 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                    [Pvar (implode (lit "v1"))],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                    [Pvar (implode (lit "v2"))],
                  Mat (Ident («namespace».Short (implode (lit "v2"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                        App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                          [],
                        App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
            App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
              [Pvar (implode (lit "v4"))],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                        App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                          [],
                        App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                    [Pvar (implode (lit "v3"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
                  Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                        App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                          [],
                        App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
            Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                    [Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [],
                        App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64")))))
                          [],
                        App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t"))))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])]))

/- HOL4: inferProg_env_68 = write «supported_conversion» supported_conversion_v inferProg_env_67 -/
def inferProg_env_68 : sem_env v :=
  write (implode (lit "supported_conversion")) supported_conversion_v inferProg_env_67

/- HOL4: supported_test_v =
  Closure (merge_env inferProg_env_68 (merge_env parserProg_env_132 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Long «Ast» (Short «Equal_1»))) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Long «Ast» (Short «Compare»))) [Pvar «v1»],
            App Opapp
              [App Opapp [Var (Long «List» (Short «member»)); Var (Short «v4»)];
               Con (SOME (Short «::»))
                 [Con (SOME (Long «Ast» (Short «Intt»))) [];
                  Con (SOME (Short «::»))
                    [Con (SOME (Long «Ast» (Short «Chart»))) [];
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «Ast» (Short «Wordt»))) [Con (SOME (Long «Ast» (Short «W8»))) []];
                        Con (SOME (Short «::»))
                          [Con (SOME (Long «Ast» (Short «Float64t»))) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Strt»))) []; Con (SOME (Short «[]»)) []]]]]]]);
           (Pcon (SOME (Long «Ast» (Short «Altcompare»))) [Pvar «v2»],
            App Equality [Var (Short «v4»); Con (SOME (Long «Ast» (Short «Strt»))) []])])) -/
def supported_test_v : v :=
  Closure (merge_env inferProg_env_68 (merge_env parserProg_env_132 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equal_1"))))) [],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
              [Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "member")))),
                    Ident («namespace».Short (implode (lit "v4")))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8")))))
                                  []],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Float64t")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Strt")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]]]]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Altcompare")))))
              [Pvar (implode (lit "v2"))],
            App Equality
              [Ident («namespace».Short (implode (lit "v4"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) []])]))

/- HOL4: inferProg_env_69 = write «supported_test» supported_test_v inferProg_env_68 -/
def inferProg_env_69 : sem_env v := write (implode (lit "supported_test")) supported_test_v inferProg_env_68

end inferProg
