import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.InferProg
import CakeML.Compiler.Bootstrap.Translation.PrintingProg
import CakeML.Compiler.Inference.Infer
import CakeML.Compiler.Printing.AddPrintVals
import CakeML.Compiler.Printing.PrintTweaks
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
import CakeML.Translator.MlTranslator
import CakeML.Translator.Monadic.MonadBase.MlMonadBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg9
import CakeML.Compiler.Bootstrap.Translation.Generated.BasisDefProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace printingProg
open HOL
open AstProg (DEC_TYPE ID_TYPE)
open addPrintVals (type_names)
open ast (App Arith Compare Con Equality Fun Ident If IntLit IntT Leq Let ListAppend Lit Lt Mat Opapp Pcon Pvar StrLit Strcat Test arith dec exp locs op opb pat prim_type test)
open basis_defProg (basis_defProg_env_0)
open from_labProg (NAMESPACE_NAMESPACE_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open infer (inf_env infer_ds infer_st)
open inferProg (infer_ds_side)
open ml_monadBase (M_failure exc)
open ml_prog (empty_env eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE STRING_TYPE build_state no_change_refs)
open mlstring (implode mlstring strcat)
open printTweaks (add_err_message add_print_from_opts print_failure_message read_next_dec)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp state store_v v)
open std_prelude (OPTION_TYPE)

/- HOL4: typedectopp_con_x_i_pat_v =
  Closure (merge_env empty_env (merge_env basis_defProg_env_0 init_env)) «v2»
    (Fun «v3»
       (Con (SOME (Long «Ast» (Short «Pcon»)))
          [Var (Short «v2»);
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «genlist»));
                 Fun «v1»
                   (Con (SOME (Long «Ast» (Short «Pvar»)))
                      [App Opapp
                         [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «x»)];
                          App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]]])]; Var (Short «v3»)]])) -/
def typedectopp_con_x_i_pat_v : v :=
  Closure (merge_env empty_env (merge_env basis_defProg_env_0 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
        [Ident («namespace».Short (implode (lit "v2"))),
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "genlist")))),
                  Fun (implode (lit "v1"))
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "String"))
                                    («namespace».Short (implode (lit "strcat")))),
                                Lit (StrLit (implode (lit "x")))],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "Int"))
                                    («namespace».Short (implode (lit "toString")))),
                                Ident («namespace».Short (implode (lit "v1")))]]])],
              Ident («namespace».Short (implode (lit "v3")))]]))

/- HOL4: printingProg_env = write «typedectopp_con_x_i_pat» typedectopp_con_x_i_pat_v empty_env -/
def printingProg_env : sem_env v :=
  write (implode (lit "typedectopp_con_x_i_pat")) typedectopp_con_x_i_pat_v empty_env

/- HOL4: typedectopp_pppre_v =
  Closure (merge_env printingProg_env (merge_env basis_defProg_env_0 init_env)) «v1»
    (App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «pp_»)]; Var (Short «v1»)]) -/
def typedectopp_pppre_v : v :=
  Closure (merge_env printingProg_env (merge_env basis_defProg_env_0 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
            Lit (StrLit (implode (lit "pp_")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: printingProg_env_0 = write «typedectopp_pppre» typedectopp_pppre_v printingProg_env -/
def printingProg_env_0 : sem_env v :=
  write (implode (lit "typedectopp_pppre")) typedectopp_pppre_v printingProg_env

/- HOL4: ast_apps_v =
  Recclosure (merge_env printingProg_env_0 (merge_env basis_defProg_env_0 init_env))
    [(«ast_apps»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «ast_apps»);
                   Con (SOME (Long «Ast» (Short «App»)))
                     [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                      Con (SOME (Short «::»))
                        [Var (Short «v3»); Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []]]]];
                Var (Short «v1»)])]))] «ast_apps» -/
def ast_apps_v : v :=
  Recclosure (merge_env printingProg_env_0 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "ast_apps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "ast_apps"))),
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
    (implode (lit "ast_apps"))

/- HOL4: printingProg_env_1 = write «ast_apps» ast_apps_v printingProg_env_0 -/
def printingProg_env_1 : sem_env v := write (implode (lit "ast_apps")) ast_apps_v printingProg_env_0

/- HOL4: typedectopp_mod_pp_v =
  Closure (merge_env printingProg_env_1 (merge_env basis_defProg_env_0 init_env)) «v1»
    (Con (SOME (Long «Ast» (Short «Long»))) [Lit (StrLit «PrettyPrinter»); Var (Short «v1»)]) -/
def typedectopp_mod_pp_v : v :=
  Closure (merge_env printingProg_env_1 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
      [Lit (StrLit (implode (lit "PrettyPrinter"))), Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: printingProg_env_2 = write «typedectopp_mod_pp» typedectopp_mod_pp_v printingProg_env_1 -/
def printingProg_env_2 : sem_env v :=
  write (implode (lit "typedectopp_mod_pp")) typedectopp_mod_pp_v printingProg_env_1

/- HOL4: typedectopp_mk_list_exp_v =
  Recclosure (merge_env printingProg_env_2 (merge_env basis_defProg_env_0 init_env))
    [(«typedectopp_mk_list_exp»,«v3»,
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
                  [App Opapp [Var (Short «typedectopp_mk_list_exp»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]])])]
    «typedectopp_mk_list_exp» -/
def typedectopp_mk_list_exp_v : v :=
  Recclosure (merge_env printingProg_env_2 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "typedectopp_mk_list_exp"), implode (lit "v3"),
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
                            [Ident («namespace».Short (implode (lit "typedectopp_mk_list_exp"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])])]
    (implode (lit "typedectopp_mk_list_exp"))

/- HOL4: printingProg_env_3 = write «typedectopp_mk_list_exp» typedectopp_mk_list_exp_v printingProg_env_2 -/
def printingProg_env_3 : sem_env v :=
  write (implode (lit "typedectopp_mk_list_exp")) typedectopp_mk_list_exp_v printingProg_env_2

/- HOL4: typedectopp_x_i_list_f_apps_v =
  Closure (merge_env printingProg_env_3 (merge_env basis_defProg_env_0 init_env)) «v3»
    (App Opapp
       [Var (Short «typedectopp_mk_list_exp»);
        App Opapp
          [App Opapp
             [Var (Long «List» (Short «mapi»));
              Fun «v2»
                (Fun «v1»
                   (Con (SOME (Long «Ast» (Short «App»)))
                      [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                       Con (SOME (Short «::»))
                         [Var (Short «v1»);
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «Ast» (Short «Ident»)))
                               [Con (SOME (Long «Ast» (Short «Short»)))
                                  [App Opapp
                                     [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «x»)];
                                      App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v2»)]]]];
                             Con (SOME (Short «[]»)) []]]]))]; Var (Short «v3»)]]) -/
def typedectopp_x_i_list_f_apps_v : v :=
  Closure (merge_env printingProg_env_3 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v3"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "typedectopp_mk_list_exp"))),
        App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "mapi")))),
                Fun (implode (lit "v2"))
                  (Fun (implode (lit "v1"))
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "String"))
                                                    («namespace».Short (implode (lit "strcat")))),
                                                Lit (StrLit (implode (lit "x")))],
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "Int"))
                                                    («namespace».Short (implode (lit "toString")))),
                                                Ident («namespace».Short (implode (lit "v2")))]]]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]))],
            Ident («namespace».Short (implode (lit "v3")))]])

/- HOL4: printingProg_env_4 = write «typedectopp_x_i_list_f_apps» typedectopp_x_i_list_f_apps_v printingProg_env_3 -/
def printingProg_env_4 : sem_env v :=
  write (implode (lit "typedectopp_x_i_list_f_apps")) typedectopp_x_i_list_f_apps_v printingProg_env_3

/- HOL4: typedectopp_pp_prefix_v =
  Recclosure (merge_env printingProg_env_4 (merge_env basis_defProg_env_0 init_env))
    [(«typedectopp_pp_prefix»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],
          Con (SOME (Long «Ast» (Short «Short»))) [App Opapp [Var (Short «typedectopp_pppre»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
          Con (SOME (Long «Ast» (Short «Long»)))
            [Var (Short «v3»); App Opapp [Var (Short «typedectopp_pp_prefix»); Var (Short «v2»)]])])]
    «typedectopp_pp_prefix» -/
def typedectopp_pp_prefix_v : v :=
  Recclosure (merge_env printingProg_env_4 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "typedectopp_pp_prefix"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "typedectopp_pppre"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Ident («namespace».Short (implode (lit "v3"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "typedectopp_pp_prefix"))

/- HOL4: printingProg_env_5 = write «typedectopp_pp_prefix» typedectopp_pp_prefix_v printingProg_env_4 -/
def printingProg_env_5 : sem_env v :=
  write (implode (lit "typedectopp_pp_prefix")) typedectopp_pp_prefix_v printingProg_env_4

/- HOL4: typedectopp_id_to_str_v =
  Recclosure (merge_env printingProg_env_5 (merge_env basis_defProg_env_0 init_env))
    [(«typedectopp_id_to_str»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
          App Opapp
            [App Opapp
               [Var (Long «String» (Short «strcat»));
                App Opapp [App Opapp [Var (Long «String» (Short «strcat»)); Var (Short «v3»)]; Lit (StrLit «.»)]];
             App Opapp [Var (Short «typedectopp_id_to_str»); Var (Short «v2»)]])])] «typedectopp_id_to_str» -/
def typedectopp_id_to_str_v : v :=
  Recclosure (merge_env printingProg_env_5 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "typedectopp_id_to_str"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [Pvar (implode (lit "v1"))],
              Ident («namespace».Short (implode (lit "v1")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                      App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "String"))
                                  («namespace».Short (implode (lit "strcat")))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Lit (StrLit (implode (lit ".")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "typedectopp_id_to_str"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "typedectopp_id_to_str"))

/- HOL4: printingProg_env_6 = write «typedectopp_id_to_str» typedectopp_id_to_str_v printingProg_env_5 -/
def printingProg_env_6 : sem_env v :=
  write (implode (lit "typedectopp_id_to_str")) typedectopp_id_to_str_v printingProg_env_5

/- HOL4: typedectopp_pp_of_ast_t_v =
  Recclosure (merge_env printingProg_env_6 (merge_env basis_defProg_env_0 init_env))
    [(«typedectopp_pp_of_ast_t»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Long «Ast» (Short «Atvar»))) [Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Ident»)))
               [App Opapp
                  [Var (Short «typedectopp_pp_prefix»); Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]]]);
            (Pcon (SOME (Long «Ast» (Short «Atfun»))) [Pvar «v3»; Pvar «v2»],
             Con (SOME (Long «Ast» (Short «Fun»)))
               [Lit (StrLit «x»);
                Con (SOME (Long «Ast» (Short «Ident»)))
                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «pp_fun»)]]]);
            (Pcon (SOME (Long «Ast» (Short «Attup»))) [Pvar «v4»],
             Con (SOME (Long «Ast» (Short «Fun»)))
               [Lit (StrLit «x»);
                Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [App Opapp
                           [Var (Short «typedectopp_mod_pp»);
                            Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «tuple»)]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «Mat»)))
                           [Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «x»)]];
                            Con (SOME (Short «::»))
                              [Con NONE
                                 [App Opapp
                                    [App Opapp [Var (Short «typedectopp_con_x_i_pat»); Con (SOME (Short «None»)) []];
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]];
                                  App Opapp
                                    [Var (Short «typedectopp_x_i_list_f_apps»);
                                     App Opapp
                                       [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v10»)];
                                        Var (Short «v4»)]]]; Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]]);
            (Pcon (SOME (Long «Ast» (Short «Atapp»))) [Pvar «v8»; Pvar «v7»],
             Mat
               (App Opapp
                  [App Opapp [Var (Long «from_cakeProg» (Short «namespace_nslookup»)); Var (Short «v10»)];
                   Var (Short «v7»)])
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp
                   [App Opapp
                      [Var (Short «ast_apps»);
                       Con (SOME (Long «Ast» (Short «Ident»)))
                         [App Opapp [Var (Short «typedectopp_pp_prefix»); Var (Short «v7»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v10»)]; Var (Short «v8»)]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                 Mat (Var (Short «v6»))
                   [(Pcon (SOME (Short «None»)) [],
                     Con (SOME (Long «Ast» (Short «Fun»)))
                       [Lit (StrLit «x»);
                        Con (SOME (Long «Ast» (Short «App»)))
                          [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                [App Opapp
                                   [Var (Short «typedectopp_mod_pp»);
                                    Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «unprintable»)]]];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                   [Con (SOME (Long «Ast» (Short «Strlit»)))
                                      [App Opapp [Var (Short «typedectopp_id_to_str»); Var (Short «v7»)]]];
                                 Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                     App Opapp
                       [App Opapp
                          [Var (Short «ast_apps»);
                           Con (SOME (Long «Ast» (Short «Ident»)))
                             [App Opapp [Var (Short «typedectopp_pp_prefix»); Var (Short «v5»)]]];
                        App Opapp
                          [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v10»)]; Var (Short «v8»)]])])])]));
     («typedectopp_pp_of_ast_ts»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «typedectopp_pp_of_ast_t»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «typedectopp_pp_of_ast_t» -/
def typedectopp_pp_of_ast_t_v : v :=
  Recclosure (merge_env printingProg_env_6 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "typedectopp_pp_of_ast_t"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atvar")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Ident («namespace».Short (implode (lit "v1")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atfun")))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Lit (StrLit (implode (lit "x"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode (lit "pp_fun")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Attup")))))
                  [Pvar (implode (lit "v4"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Lit (StrLit (implode (lit "x"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "typedectopp_mod_pp"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Lit (StrLit (implode (lit "tuple")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Lit (StrLit (implode (lit "x")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "typedectopp_con_x_i_pat"))),
                                                    Con (some («namespace».Short (implode (lit "None")))) []],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v4")))]],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "typedectopp_x_i_list_f_apps"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "typedectopp_pp_of_ast_ts"))),
                                                        Ident («namespace».Short (implode (lit "v10")))],
                                                    Ident («namespace».Short (implode (lit "v4")))]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_cakeProg"))
                              («namespace».Short (implode (lit "namespace_nslookup")))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "ast_apps"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                                      Ident («namespace».Short (implode (lit "v7")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_ts"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v8")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Lit (StrLit (implode (lit "x"))),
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
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "typedectopp_mod_pp"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [Lit (StrLit (implode (lit "unprintable")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lit")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Strlit")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "typedectopp_id_to_str"))),
                                                        Ident («namespace».Short (implode (lit "v7")))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_apps"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                                            Ident («namespace».Short (implode (lit "v5")))]]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_ts"))),
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v8")))]])])])])),
      (implode (lit "typedectopp_pp_of_ast_ts"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_t"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_ts"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "typedectopp_pp_of_ast_t"))

/- HOL4: typedectopp_pp_of_ast_ts_v =
  Recclosure (merge_env printingProg_env_6 (merge_env basis_defProg_env_0 init_env))
    [(«typedectopp_pp_of_ast_t»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Long «Ast» (Short «Atvar»))) [Pvar «v1»],
             Con (SOME (Long «Ast» (Short «Ident»)))
               [App Opapp
                  [Var (Short «typedectopp_pp_prefix»); Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v1»)]]]);
            (Pcon (SOME (Long «Ast» (Short «Atfun»))) [Pvar «v3»; Pvar «v2»],
             Con (SOME (Long «Ast» (Short «Fun»)))
               [Lit (StrLit «x»);
                Con (SOME (Long «Ast» (Short «Ident»)))
                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «pp_fun»)]]]);
            (Pcon (SOME (Long «Ast» (Short «Attup»))) [Pvar «v4»],
             Con (SOME (Long «Ast» (Short «Fun»)))
               [Lit (StrLit «x»);
                Con (SOME (Long «Ast» (Short «App»)))
                  [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                   Con (SOME (Short «::»))
                     [Con (SOME (Long «Ast» (Short «Ident»)))
                        [App Opapp
                           [Var (Short «typedectopp_mod_pp»);
                            Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «tuple»)]]];
                      Con (SOME (Short «::»))
                        [Con (SOME (Long «Ast» (Short «Mat»)))
                           [Con (SOME (Long «Ast» (Short «Ident»)))
                              [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «x»)]];
                            Con (SOME (Short «::»))
                              [Con NONE
                                 [App Opapp
                                    [App Opapp [Var (Short «typedectopp_con_x_i_pat»); Con (SOME (Short «None»)) []];
                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]];
                                  App Opapp
                                    [Var (Short «typedectopp_x_i_list_f_apps»);
                                     App Opapp
                                       [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v10»)];
                                        Var (Short «v4»)]]]; Con (SOME (Short «[]»)) []]]; Con (SOME (Short «[]»)) []]]]]);
            (Pcon (SOME (Long «Ast» (Short «Atapp»))) [Pvar «v8»; Pvar «v7»],
             Mat
               (App Opapp
                  [App Opapp [Var (Long «from_cakeProg» (Short «namespace_nslookup»)); Var (Short «v10»)];
                   Var (Short «v7»)])
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp
                   [App Opapp
                      [Var (Short «ast_apps»);
                       Con (SOME (Long «Ast» (Short «Ident»)))
                         [App Opapp [Var (Short «typedectopp_pp_prefix»); Var (Short «v7»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v10»)]; Var (Short «v8»)]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                 Mat (Var (Short «v6»))
                   [(Pcon (SOME (Short «None»)) [],
                     Con (SOME (Long «Ast» (Short «Fun»)))
                       [Lit (StrLit «x»);
                        Con (SOME (Long «Ast» (Short «App»)))
                          [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                           Con (SOME (Short «::»))
                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                [App Opapp
                                   [Var (Short «typedectopp_mod_pp»);
                                    Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «unprintable»)]]];
                              Con (SOME (Short «::»))
                                [Con (SOME (Long «Ast» (Short «Lit»)))
                                   [Con (SOME (Long «Ast» (Short «Strlit»)))
                                      [App Opapp [Var (Short «typedectopp_id_to_str»); Var (Short «v7»)]]];
                                 Con (SOME (Short «[]»)) []]]]]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                     App Opapp
                       [App Opapp
                          [Var (Short «ast_apps»);
                           Con (SOME (Long «Ast» (Short «Ident»)))
                             [App Opapp [Var (Short «typedectopp_pp_prefix»); Var (Short «v5»)]]];
                        App Opapp
                          [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v10»)]; Var (Short «v8»)]])])])]));
     («typedectopp_pp_of_ast_ts»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «typedectopp_pp_of_ast_t»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «typedectopp_pp_of_ast_ts»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «typedectopp_pp_of_ast_ts» -/
def typedectopp_pp_of_ast_ts_v : v :=
  Recclosure (merge_env printingProg_env_6 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "typedectopp_pp_of_ast_t"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atvar")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Ident («namespace».Short (implode (lit "v1")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atfun")))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Lit (StrLit (implode (lit "x"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                          [Lit (StrLit (implode (lit "pp_fun")))]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Attup")))))
                  [Pvar (implode (lit "v4"))],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Lit (StrLit (implode (lit "x"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "typedectopp_mod_pp"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Lit (StrLit (implode (lit "tuple")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Lit (StrLit (implode (lit "x")))]],
                                    Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "typedectopp_con_x_i_pat"))),
                                                    Con (some («namespace».Short (implode (lit "None")))) []],
                                                App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "length")))),
                                                    Ident («namespace».Short (implode (lit "v4")))]],
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "typedectopp_x_i_list_f_apps"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "typedectopp_pp_of_ast_ts"))),
                                                        Ident («namespace».Short (implode (lit "v10")))],
                                                    Ident («namespace».Short (implode (lit "v4")))]]],
                                        Con (some («namespace».Short (implode (lit "[]")))) []]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_cakeProg"))
                              («namespace».Short (implode (lit "namespace_nslookup")))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      Ident («namespace».Short (implode (lit "v7")))])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "ast_apps"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                                      Ident («namespace».Short (implode (lit "v7")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_ts"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v8")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Lit (StrLit (implode (lit "x"))),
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
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "typedectopp_mod_pp"))),
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Short")))))
                                                  [Lit (StrLit (implode (lit "unprintable")))]]],
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Lit")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Strlit")))))
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short (implode (lit "typedectopp_id_to_str"))),
                                                        Ident («namespace».Short (implode (lit "v7")))]]],
                                            Con (some («namespace».Short (implode (lit "[]")))) []]]]]),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "ast_apps"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                                            Ident («namespace».Short (implode (lit "v5")))]]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_ts"))),
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v8")))]])])])])),
      (implode (lit "typedectopp_pp_of_ast_ts"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_t"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_ts"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "typedectopp_pp_of_ast_ts"))

/- HOL4: printingProg_env_7 =
  write «typedectopp_pp_of_ast_t» typedectopp_pp_of_ast_t_v
    (write «typedectopp_pp_of_ast_ts» typedectopp_pp_of_ast_ts_v printingProg_env_6) -/
def printingProg_env_7 : sem_env v :=
  write (implode (lit "typedectopp_pp_of_ast_t")) typedectopp_pp_of_ast_t_v
    (write (implode (lit "typedectopp_pp_of_ast_ts")) typedectopp_pp_of_ast_ts_v printingProg_env_6)

/- HOL4: typedectopp_mk_pps_for_type_v =
  Closure (merge_env printingProg_env_7 (merge_env basis_defProg_env_0 init_env)) «v15»
    (Fun «v16»
       (Mat (Var (Short «v16»))
          [(Pcon NONE [Pvar «v14»; Pvar «v13»],
            Mat (Var (Short «v13»))
              [(Pcon NONE [Pvar «v12»; Pvar «v11»],
                Let (SOME «v3»)
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Long «List» (Short «foldr»));
                            Fun «v7»
                              (Fun «v6»
                                 (Mat (Var (Short «v6»))
                                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                      Con NONE
                                        [App Opapp [Var (Short «typedectopp_pppre»); Var (Short «v7»)];
                                         Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v5»); Var (Short «v4»)]])]))];
                         Con NONE
                           [Lit (StrLit «x»);
                            Con (SOME (Long «Ast» (Short «Mat»)))
                              [Con (SOME (Long «Ast» (Short «Ident»)))
                                 [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «x»)]];
                               App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «map»));
                                     Fun «v10»
                                       (Mat (Var (Short «v10»))
                                          [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «typedectopp_con_x_i_pat»);
                                                     Con (SOME (Short «Some»))
                                                       [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v9»)]]];
                                                  App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]];
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Short «ast_apps»);
                                                     Con (SOME (Long «Ast» (Short «Ident»)))
                                                       [App Opapp
                                                          [Var (Short «typedectopp_mod_pp»);
                                                           Con (SOME (Long «Ast» (Short «Short»)))
                                                             [Lit (StrLit «app_block»)]]]];
                                                  Con (SOME (Short «::»))
                                                    [Con (SOME (Long «Ast» (Short «Lit»)))
                                                       [Con (SOME (Long «Ast» (Short «Strlit»))) [Var (Short «v9»)]];
                                                     Con (SOME (Short «::»))
                                                       [App Opapp
                                                          [Var (Short «typedectopp_x_i_list_f_apps»);
                                                           App Opapp
                                                             [App Opapp
                                                                [Var (Long «List» (Short «map»));
                                                                 App Opapp
                                                                   [Var (Short «typedectopp_pp_of_ast_t»);
                                                                    Var (Short «v15»)]]; Var (Short «v8»)]];
                                                        Con (SOME (Short «[]»)) []]]]])])]; Var (Short «v11»)]]]];
                      Var (Short «v14»)])
                  (Mat (Var (Short «v3»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       Con NONE
                         [App Opapp [Var (Short «typedectopp_pppre»); Var (Short «v12»)];
                          Con NONE [Var (Short «v2»); Var (Short «v1»)]])]))])])) -/
def typedectopp_mk_pps_for_type_v : v :=
  Closure (merge_env printingProg_env_7 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Mat (Ident («namespace».Short (implode (lit "v16"))))
        [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
            Mat (Ident («namespace».Short (implode (lit "v13"))))
              [(Pcon none [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Let (some (implode (lit "v3")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                                Fun (implode (lit "v7"))
                                  (Fun (implode (lit "v6"))
                                    (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                          Con none
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "typedectopp_pppre"))),
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Fun")))))
                                                [Ident («namespace».Short (implode (lit "v5"))),
                                                  Ident («namespace».Short (implode (lit "v4")))]])]))],
                            Con none
                              [Lit (StrLit (implode (lit "x"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Lit (StrLit (implode (lit "x")))]],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Fun (implode (lit "v10"))
                                              (Mat (Ident («namespace».Short (implode (lit "v10"))))
                                                [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "typedectopp_con_x_i_pat"))),
                                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Short")))))
                                                                      [Ident
                                                                          («namespace».Short (implode (lit "v9")))]]],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "length")))),
                                                                Ident («namespace».Short (implode (lit "v8")))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "ast_apps"))),
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Ident")))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "typedectopp_mod_pp"))),
                                                                        Con
                                                                          (some
                                                                            («namespace».Long (implode (lit "Ast"))
                                                                              («namespace».Short
                                                                                (implode (lit "Short")))))
                                                                          [Lit (StrLit (implode (lit "app_block")))]]]],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Lit")))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "Ast"))
                                                                          («namespace».Short (implode (lit "Strlit")))))
                                                                      [Ident («namespace».Short (implode (lit "v9")))]],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit "typedectopp_x_i_list_f_apps"))),
                                                                        App Opapp
                                                                          [App Opapp
                                                                              [Ident
                                                                                  («namespace».Long
                                                                                    (implode (lit "List"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "map")))),
                                                                                App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "typedectopp_pp_of_ast_t"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v15")))]],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v8")))]],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]])])],
                                        Ident («namespace».Short (implode (lit "v11")))]]]],
                        Ident («namespace».Short (implode (lit "v14")))])
                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_pppre"))),
                                  Ident («namespace».Short (implode (lit "v12")))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]])]))])]))

/- HOL4: printingProg_env_8 = write «typedectopp_mk_pps_for_type» typedectopp_mk_pps_for_type_v printingProg_env_7 -/
def printingProg_env_8 : sem_env v :=
  write (implode (lit "typedectopp_mk_pps_for_type")) typedectopp_mk_pps_for_type_v printingProg_env_7

/- HOL4: typedectopp_mk_pp_type_v =
  Closure (merge_env printingProg_env_8 (merge_env basis_defProg_env_0 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «Ast» (Short «Dletrec»)))
          [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
           App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 App Opapp [Var (Short «typedectopp_mk_pps_for_type»); Var (Short «v1»)]]; Var (Short «v2»)]])) -/
def typedectopp_mk_pp_type_v : v :=
  Closure (merge_env printingProg_env_8 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
          App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "typedectopp_mk_pps_for_type"))),
                      Ident («namespace».Short (implode (lit "v1")))]],
              Ident («namespace».Short (implode (lit "v2")))]]))

/- HOL4: printingProg_env_9 = write «typedectopp_mk_pp_type» typedectopp_mk_pp_type_v printingProg_env_8 -/
def printingProg_env_9 : sem_env v :=
  write (implode (lit "typedectopp_mk_pp_type")) typedectopp_mk_pp_type_v printingProg_env_8

/- HOL4: typedectopp_mk_pp_tabbrev_v =
  Closure (merge_env printingProg_env_9 (merge_env basis_defProg_env_0 init_env)) «v5»
    (Fun «v7»
       (Fun «v6»
          (Fun «v4»
             (Let (SOME «v1»)
                (App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «foldr»));
                          Fun «v3»
                            (Fun «v2»
                               (Con (SOME (Long «Ast» (Short «Fun»)))
                                  [App Opapp [Var (Short «typedectopp_pppre»); Var (Short «v3»)]; Var (Short «v2»)]))];
                       App Opapp [App Opapp [Var (Short «typedectopp_pp_of_ast_t»); Var (Short «v5»)]; Var (Short «v4»)]];
                    Var (Short «v7»)])
                (Con (SOME (Long «Ast» (Short «Dlet»)))
                   [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                    Con (SOME (Long «Ast» (Short «Pvar»)))
                      [App Opapp [Var (Short «typedectopp_pppre»); Var (Short «v6»)]];
                    Con (SOME (Long «Ast» (Short «Fun»)))
                      [Lit (StrLit «x»);
                       Con (SOME (Long «Ast» (Short «App»)))
                         [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                          Con (SOME (Short «::»))
                            [Var (Short «v1»);
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «Ast» (Short «Ident»)))
                                  [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «x»)]];
                                Con (SOME (Short «[]»)) []]]]]]))))) -/
def typedectopp_mk_pp_tabbrev_v : v :=
  Closure (merge_env printingProg_env_9 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v6"))
        (Fun (implode (lit "v4"))
          (Let (some (implode (lit "v1")))
            (App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                        Fun (implode (lit "v3"))
                          (Fun (implode (lit "v2"))
                            (Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "typedectopp_pppre"))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Ident («namespace».Short (implode (lit "v2")))]))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "typedectopp_pp_of_ast_t"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v4")))]],
                Ident («namespace».Short (implode (lit "v7")))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "typedectopp_pppre"))),
                        Ident («namespace».Short (implode (lit "v6")))]],
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Lit (StrLit (implode (lit "x"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v1"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Ident")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Lit (StrLit (implode (lit "x")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]]])))))

/- HOL4: printingProg_env_10 = write «typedectopp_mk_pp_tabbrev» typedectopp_mk_pp_tabbrev_v printingProg_env_9 -/
def printingProg_env_10 : sem_env v :=
  write (implode (lit "typedectopp_mk_pp_tabbrev")) typedectopp_mk_pp_tabbrev_v printingProg_env_9

/- HOL4: typedectopp_pps_for_dec_v =
  Closure (merge_env printingProg_env_10 (merge_env basis_defProg_env_0 init_env)) «v22»
    (Fun «v23»
       (Mat (Var (Short «v23»))
          [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Con (SOME (Short «[]»)) []);
           (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «[]»)) []);
           (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
            Con (SOME (Short «::»))
              [App Opapp [App Opapp [Var (Short «typedectopp_mk_pp_type»); Var (Short «v22»)]; Var (Short «v6»)];
               Con (SOME (Short «[]»)) []]);
           (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
            Con (SOME (Short «::»))
              [App Opapp
                 [App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «typedectopp_mk_pp_tabbrev»); Var (Short «v22»)]; Var (Short «v10»)];
                     Var (Short «v9»)]; Var (Short «v8»)]; Con (SOME (Short «[]»)) []]);
           (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Con (SOME (Short «[]»)) []);
           (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «[]»)) []);
           (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],Con (SOME (Short «[]»)) []);
           (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],Con (SOME (Short «[]»)) []);
           (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],Con (SOME (Short «[]»)) [])])) -/
def typedectopp_pps_for_dec_v : v :=
  Closure (merge_env printingProg_env_10 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v22"))
    (Fun (implode (lit "v23"))
      (Mat (Ident («namespace».Short (implode (lit "v23"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "[]")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Con (some («namespace».Short (implode (lit "[]")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
              [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "typedectopp_mk_pp_type"))),
                        Ident («namespace».Short (implode (lit "v22")))],
                    Ident («namespace».Short (implode (lit "v6")))],
                Con (some («namespace».Short (implode (lit "[]")))) []]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                Pvar (implode (lit "v8"))],
            Con (some («namespace».Short (implode (lit "::"))))
              [App Opapp
                  [App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "typedectopp_mk_pp_tabbrev"))),
                                Ident («namespace».Short (implode (lit "v22")))],
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v9")))],
                    Ident («namespace».Short (implode (lit "v8")))],
                Con (some («namespace».Short (implode (lit "[]")))) []]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
              [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
            Con (some («namespace».Short (implode (lit "[]")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
              [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
            Con (some («namespace».Short (implode (lit "[]")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
              [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
            Con (some («namespace».Short (implode (lit "[]")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
              [Pvar (implode (lit "v19"))],
            Con (some («namespace».Short (implode (lit "[]")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
              [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
            Con (some («namespace».Short (implode (lit "[]")))) [])]))

/- HOL4: printingProg_env_11 = write «typedectopp_pps_for_dec» typedectopp_pps_for_dec_v printingProg_env_10 -/
def printingProg_env_11 : sem_env v :=
  write (implode (lit "typedectopp_pps_for_dec")) typedectopp_pps_for_dec_v printingProg_env_10

/- HOL4: typedectopp_add_pp_decs_v =
  Recclosure (merge_env printingProg_env_11 (merge_env basis_defProg_env_0 init_env))
    [(«typedectopp_add_pp_decs»,«v24»,
      Fun «v25»
        (Mat (Var (Short «v25»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v23»; Pvar «v22»],
             Mat (Var (Short «v23»))
               [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                 App ListAppend
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_pps_for_dec»); Var (Short «v24»)];
                          Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
                 App ListAppend
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_pps_for_dec»); Var (Short «v24»)];
                          Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
                 App ListAppend
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_pps_for_dec»); Var (Short «v24»)];
                          Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                 App ListAppend
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                         [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_pps_for_dec»); Var (Short «v24»)];
                          Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                            [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                 App ListAppend
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_pps_for_dec»); Var (Short «v24»)];
                          Con (SOME (Long «Ast» (Short «Dexn»)))
                            [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Dmod»)))
                      [Var (Short «v16»);
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v15»)]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],
                 Con (SOME (Short «::»))
                   [Con (SOME (Long «Ast» (Short «Dlocal»)))
                      [App Opapp
                         [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v18»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v17»)]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],
                 App ListAppend
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v19»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_pps_for_dec»); Var (Short «v24»)];
                          Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v19»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]]);
                (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],
                 App ListAppend
                   [Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v21»); Var (Short «v20»)];
                       App Opapp
                         [App Opapp [Var (Short «typedectopp_pps_for_dec»); Var (Short «v24»)];
                          Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v21»); Var (Short «v20»)]]];
                    App Opapp [App Opapp [Var (Short «typedectopp_add_pp_decs»); Var (Short «v24»)]; Var (Short «v22»)]])])]))]
    «typedectopp_add_pp_decs» -/
def typedectopp_add_pp_decs_v : v :=
  Recclosure (merge_env printingProg_env_11 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "typedectopp_add_pp_decs"), implode (lit "v24"),
        Fun (implode (lit "v25"))
          (Mat (Ident («namespace».Short (implode (lit "v25"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                Mat (Ident («namespace».Short (implode (lit "v23"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pps_for_dec"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dlet")))))
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                        [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Dletrec")))))
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pps_for_dec"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dletrec")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v4")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                        [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                                [Ident («namespace».Short (implode (lit "v7"))),
                                  Ident («namespace».Short (implode (lit "v6")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pps_for_dec"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dtype")))))
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v6")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                        [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                          Pvar (implode (lit "v8"))],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Dtabbrev")))))
                                [Ident («namespace».Short (implode (lit "v11"))),
                                  Ident («namespace».Short (implode (lit "v10"))),
                                  Ident («namespace».Short (implode (lit "v9"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pps_for_dec"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dtabbrev")))))
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v9"))),
                                      Ident («namespace».Short (implode (lit "v8")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                                [Ident («namespace».Short (implode (lit "v14"))),
                                  Ident («namespace».Short (implode (lit "v13"))),
                                  Ident («namespace».Short (implode (lit "v12")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pps_for_dec"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dexn")))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13"))),
                                      Ident («namespace».Short (implode (lit "v12")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                            [Ident («namespace».Short (implode (lit "v16"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v15")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v18")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v17")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                        [Pvar (implode (lit "v19"))],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                                [Ident («namespace».Short (implode (lit "v19")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pps_for_dec"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Denv")))))
                                    [Ident («namespace».Short (implode (lit "v19")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                      App ListAppend
                        [Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                                [Ident («namespace».Short (implode (lit "v21"))),
                                  Ident («namespace».Short (implode (lit "v20")))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "typedectopp_pps_for_dec"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dopen")))))
                                    [Ident («namespace».Short (implode (lit "v21"))),
                                      Ident («namespace».Short (implode (lit "v20")))]]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v22")))]])])]))]
    (implode (lit "typedectopp_add_pp_decs"))

/- HOL4: printingProg_env_12 = write «typedectopp_add_pp_decs» typedectopp_add_pp_decs_v printingProg_env_11 -/
def printingProg_env_12 : sem_env v :=
  write (implode (lit "typedectopp_add_pp_decs")) typedectopp_add_pp_decs_v printingProg_env_11

/- HOL4: printingProg_env_13 =
  write_cons «Recordtypetype_names» (2,TypeStamp «Recordtypetype_names» 183 0) printingProg_env_12 -/
def printingProg_env_13 : sem_env v :=
  write_cons (implode (lit "Recordtypetype_names")) (2, TypeStamp (implode (lit "Recordtypetype_names")) 183 0)
    printingProg_env_12

/- HOL4: addprintvals_recordtypetype_namesseldefid_map_v =
  Closure (merge_env printingProg_env_13 (merge_env basis_defProg_env_0 init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypetype_names»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def addprintvals_recordtypetype_namesseldefid_map_v : v :=
  Closure (merge_env printingProg_env_13 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypetype_names"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: printingProg_env_14 =
  write «addprintvals_recordtypetype_namesseldefid_map» addprintvals_recordtypetype_namesseldefid_map_v
    printingProg_env_13 -/
def printingProg_env_14 : sem_env v :=
  write (implode (lit "addprintvals_recordtypetype_namesseldefid_map")) addprintvals_recordtypetype_namesseldefid_map_v
    printingProg_env_13

/- HOL4: addprintvals_recordtypetype_namesseldefpp_fixes_v =
  Closure (merge_env printingProg_env_14 (merge_env basis_defProg_env_0 init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Recordtypetype_names»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def addprintvals_recordtypetype_namesseldefpp_fixes_v : v :=
  Closure (merge_env printingProg_env_14 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypetype_names"))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: printingProg_env_15 =
  write «addprintvals_recordtypetype_namesseldefpp_fixes» addprintvals_recordtypetype_namesseldefpp_fixes_v
    printingProg_env_14 -/
def printingProg_env_15 : sem_env v :=
  write (implode (lit "addprintvals_recordtypetype_namesseldefpp_fixes"))
    addprintvals_recordtypetype_namesseldefpp_fixes_v printingProg_env_14

/- HOL4: addprintvals_recordtypetype_namesseldefid_map_fupd_v =
  Closure (merge_env printingProg_env_15 (merge_env basis_defProg_env_0 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypetype_names»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypetype_names»)) [App Opapp [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def addprintvals_recordtypetype_namesseldefid_map_fupd_v : v :=
  Closure (merge_env printingProg_env_15 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypetype_names"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypetype_names"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: printingProg_env_16 =
  write «addprintvals_recordtypetype_namesseldefid_map_fupd» addprintvals_recordtypetype_namesseldefid_map_fupd_v
    printingProg_env_15 -/
def printingProg_env_16 : sem_env v :=
  write (implode (lit "addprintvals_recordtypetype_namesseldefid_map_fupd"))
    addprintvals_recordtypetype_namesseldefid_map_fupd_v printingProg_env_15

/- HOL4: addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v =
  Closure (merge_env printingProg_env_16 (merge_env basis_defProg_env_0 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Recordtypetype_names»)) [Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypetype_names»)) [Var (Short «v2»); App Opapp [Var (Short «v3»); Var (Short «v1»)]])])) -/
def addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v : v :=
  Closure (merge_env printingProg_env_16 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypetype_names"))))
              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypetype_names"))))
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: printingProg_env_17 =
  write «addprintvals_recordtypetype_namesseldefpp_fixes_fupd» addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v
    printingProg_env_16 -/
def printingProg_env_17 : sem_env v :=
  write (implode (lit "addprintvals_recordtypetype_namesseldefpp_fixes_fupd"))
    addprintvals_recordtypetype_namesseldefpp_fixes_fupd_v printingProg_env_16

/- HOL4: list_index_find_1_v =
  Recclosure (merge_env printingProg_env_17 (merge_env basis_defProg_env_0 init_env))
    [(«list_index_find_1»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                  (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v4»); Var (Short «v2»)]])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «list_index_find_1»); App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]];
                         Var (Short «v3»)]; Var (Short «v1»)]))])))] «list_index_find_1» -/
def list_index_find_1_v : v :=
  Recclosure (merge_env printingProg_env_17 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "list_index_find_1"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                    (Con (some («namespace».Short (implode (lit "Some"))))
                      [Con none
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Ident («namespace».Short (implode (lit "v2")))]])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "list_index_find_1"))),
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v4"))), Lit (IntLit (int_of_num 1))]],
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]))])))]
    (implode (lit "list_index_find_1"))

/- HOL4: printingProg_env_18 = write «list_index_find_1» list_index_find_1_v printingProg_env_17 -/
def printingProg_env_18 : sem_env v :=
  write (implode (lit "list_index_find_1")) list_index_find_1_v printingProg_env_17

/- HOL4: addprintvals_strip_tapp_fun_v =
  Recclosure (merge_env printingProg_env_18 (merge_env basis_defProg_env_0 init_env))
    [(«addprintvals_strip_tapp_fun»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Long «inferProg» (Short «Infer_tvar_db»))) [Pvar «v1»],
          Con NONE
            [Con (SOME (Short «[]»)) []; Con (SOME (Long «inferProg» (Short «Infer_tvar_db»))) [Var (Short «v1»)]]);
         (Pcon (SOME (Long «inferProg» (Short «Infer_tapp»))) [Pvar «v12»; Pvar «v11»],
          Mat (Var (Short «v12»))
            [(Pcon (SOME (Short «[]»)) [],
              Con NONE
                [Con (SOME (Short «[]»)) [];
                 Con (SOME (Long «inferProg» (Short «Infer_tapp»))) [Con (SOME (Short «[]»)) []; Var (Short «v11»)]]);
             (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
              Mat (Var (Short «v9»))
                [(Pcon (SOME (Short «[]»)) [],
                  Con NONE
                    [Con (SOME (Short «[]»)) [];
                     Con (SOME (Long «inferProg» (Short «Infer_tapp»)))
                       [Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]; Var (Short «v11»)]]);
                 (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                  Mat (Var (Short «v7»))
                    [(Pcon (SOME (Short «[]»)) [],
                      If (App (Test Equal IntT) [Var (Short «v11»); Var (Long «inferProg» (Short «tfn_num»))])
                        (Let (SOME «v4») (App Opapp [Var (Short «addprintvals_strip_tapp_fun»); Var (Short «v8»)])
                           (Mat (Var (Short «v4»))
                              [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                Con NONE
                                  [Con (SOME (Short «::»)) [Var (Short «v10»); Var (Short «v3»)]; Var (Short «v2»)])]))
                        (Con NONE
                           [Con (SOME (Short «[]»)) [];
                            Con (SOME (Long «inferProg» (Short «Infer_tapp»)))
                              [Con (SOME (Short «::»))
                                 [Var (Short «v10»);
                                  Con (SOME (Short «::»)) [Var (Short «v8»); Con (SOME (Short «[]»)) []]];
                               Var (Short «v11»)]]));
                     (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                      Con NONE
                        [Con (SOME (Short «[]»)) [];
                         Con (SOME (Long «inferProg» (Short «Infer_tapp»)))
                           [Con (SOME (Short «::»))
                              [Var (Short «v10»);
                               Con (SOME (Short «::»))
                                 [Var (Short «v8»); Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]]];
                            Var (Short «v11»)]])])])]);
         (Pcon (SOME (Long «inferProg» (Short «Infer_tuvar»))) [Pvar «v13»],
          Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Long «inferProg» (Short «Infer_tuvar»))) [Var (Short «v13»)]])])]
    «addprintvals_strip_tapp_fun» -/
def addprintvals_strip_tapp_fun_v : v :=
  Recclosure (merge_env printingProg_env_18 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "addprintvals_strip_tapp_fun"), implode (lit "v14"),
        Mat (Ident («namespace».Short (implode (lit "v14"))))
          [(Pcon
                (some
                  («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tvar_db")))))
                [Pvar (implode (lit "v1"))],
              Con none
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con
                    (some
                      («namespace».Long (implode (lit "inferProg"))
                        («namespace».Short (implode (lit "Infer_tvar_db")))))
                    [Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tapp")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Mat (Ident («namespace».Short (implode (lit "v12"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "inferProg"))
                              («namespace».Short (implode (lit "Infer_tapp")))))
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v11")))]]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "inferProg"))
                                    («namespace».Short (implode (lit "Infer_tapp")))))
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  Ident («namespace».Short (implode (lit "v11")))]]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v11"))),
                                      Ident
                                        («namespace».Long (implode (lit "inferProg"))
                                          («namespace».Short (implode (lit "tfn_num"))))])
                                  (Let (some (implode (lit "v4")))
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "addprintvals_strip_tapp_fun"))),
                                        Ident («namespace».Short (implode (lit "v8")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v4"))))
                                      [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                  Ident («namespace».Short (implode (lit "v3")))],
                                              Ident («namespace».Short (implode (lit "v2")))])]))
                                  (Con none
                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "inferProg"))
                                            («namespace».Short (implode (lit "Infer_tapp")))))
                                        [Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v8"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                                          Ident («namespace».Short (implode (lit "v11")))]])),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                Con none
                                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "inferProg"))
                                          («namespace».Short (implode (lit "Infer_tapp")))))
                                      [Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v8"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v6"))),
                                                    Ident («namespace».Short (implode (lit "v5")))]]],
                                        Ident («namespace».Short (implode (lit "v11")))]])])])]),
            (Pcon
                (some («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tuvar")))))
                [Pvar (implode (lit "v13"))],
              Con none
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con
                    (some
                      («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tuvar")))))
                    [Ident («namespace».Short (implode (lit "v13")))]])])]
    (implode (lit "addprintvals_strip_tapp_fun"))

/- HOL4: printingProg_env_19 = write «addprintvals_strip_tapp_fun» addprintvals_strip_tapp_fun_v printingProg_env_18 -/
def printingProg_env_19 : sem_env v :=
  write (implode (lit "addprintvals_strip_tapp_fun")) addprintvals_strip_tapp_fun_v printingProg_env_18

/- HOL4: addprintvals_tn_current_v =
  Closure (merge_env printingProg_env_19 (merge_env basis_defProg_env_0 init_env)) «v12»
    (Fun «v11»
       (Fun «v13»
          (Mat
             (App Opapp
                [App Opapp
                   [Var (Long «from_cakeProg» (Short «namespace_nslookup»));
                    App Opapp [Var (Long «inferProg» (Short «recordtypeinf_envseldefinf_v»)); Var (Short «v12»)]];
                 App Opapp [Var (Short «typedectopp_pp_prefix»); Var (Short «v13»)]])
             [(Pcon (SOME (Short «None»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
              (Pcon (SOME (Short «Some»)) [Pvar «v10»],
               Mat (Var (Short «v10»))
                 [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                   Let (SOME «v7») (App Opapp [Var (Short «addprintvals_strip_tapp_fun»); Var (Short «v8»)])
                     (Mat (Var (Short «v7»))
                        [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v6»)])
                            (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                            (Mat (App Opapp [Var (Long «List» (Short «last»)); Var (Short «v6»)])
                               [(Pcon (SOME (Long «inferProg» (Short «Infer_tvar_db»))) [Pvar «v1»],
                                 App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                                (Pcon (SOME (Long «inferProg» (Short «Infer_tapp»))) [Pvar «v3»; Pvar «v2»],
                                 App (Test Equal IntT) [Var (Short «v2»); Var (Short «v11»)]);
                                (Pcon (SOME (Long «inferProg» (Short «Infer_tuvar»))) [Pvar «v4»],
                                 App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]))]))])]))) -/
def addprintvals_tn_current_v : v :=
  Closure (merge_env printingProg_env_19 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v12"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v13"))
        (Mat
          (App Opapp
            [App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_cakeProg"))
                      («namespace».Short (implode (lit "namespace_nslookup")))),
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "inferProg"))
                          («namespace».Short (implode (lit "recordtypeinf_envseldefinf_v")))),
                      Ident («namespace».Short (implode (lit "v12")))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "typedectopp_pp_prefix"))),
                  Ident («namespace».Short (implode (lit "v13")))]])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
              App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v10"))],
              Mat (Ident («namespace».Short (implode (lit "v10"))))
                [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                    Let (some (implode (lit "v7")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "addprintvals_strip_tapp_fun"))),
                          Ident («namespace».Short (implode (lit "v8")))])
                      (Mat (Ident («namespace».Short (implode (lit "v7"))))
                        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            If
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "null")))),
                                  Ident («namespace».Short (implode (lit "v6")))])
                              (App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                              (Mat
                                (App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "last")))),
                                    Ident («namespace».Short (implode (lit "v6")))])
                                [(Pcon
                                      (some
                                        («namespace».Long (implode (lit "inferProg"))
                                          («namespace».Short (implode (lit "Infer_tvar_db")))))
                                      [Pvar (implode (lit "v1"))],
                                    App (Test (Compare Leq) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "inferProg"))
                                          («namespace».Short (implode (lit "Infer_tapp")))))
                                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                    App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Ident («namespace».Short (implode (lit "v11")))]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "inferProg"))
                                          («namespace».Short (implode (lit "Infer_tuvar")))))
                                      [Pvar (implode (lit "v4"))],
                                    App (Test (Compare Lt) IntT)
                                      [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]))]))])])))

/- HOL4: printingProg_env_20 = write «addprintvals_tn_current» addprintvals_tn_current_v printingProg_env_19 -/
def printingProg_env_20 : sem_env v :=
  write (implode (lit "addprintvals_tn_current")) addprintvals_tn_current_v printingProg_env_19

/- HOL4: addprintvals_find_tn_current_v =
  Closure (merge_env printingProg_env_20 (merge_env basis_defProg_env_0 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp [Var (Short «o»); App Opapp [Var (Long «Option» (Short «map»)); Var (Short «snd»)]];
           App Opapp
             [App Opapp [Var (Short «list_index_find_1»); Lit (IntLit 0)];
              App Opapp [App Opapp [Var (Short «addprintvals_tn_current»); Var (Short «v2»)]; Var (Short «v1»)]]])) -/
def addprintvals_find_tn_current_v : v :=
  Closure (merge_env printingProg_env_20 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "o"))),
              App Opapp
                [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "map")))),
                  Ident («namespace».Short (implode (lit "snd")))]],
          App Opapp
            [App Opapp [Ident («namespace».Short (implode (lit "list_index_find_1"))), Lit (IntLit (int_of_num 0))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "addprintvals_tn_current"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))]]]))

/- HOL4: printingProg_env_21 = write «addprintvals_find_tn_current» addprintvals_find_tn_current_v printingProg_env_20 -/
def printingProg_env_21 : sem_env v :=
  write (implode (lit "addprintvals_find_tn_current")) addprintvals_find_tn_current_v printingProg_env_20

/- HOL4: addprintvals_get_tn_ok_v =
  Closure (merge_env printingProg_env_21 (merge_env basis_defProg_env_0 init_env)) «v7»
    (Fun «v8»
       (Fun «v6»
          (App Opapp
             [App Opapp
                [Var (Short «option_option_bind_2»);
                 App Opapp
                   [App Opapp [Var (Short «sptree_lookup»); Var (Short «v6»)];
                    App Opapp [Var (Short «addprintvals_recordtypetype_namesseldefid_map»); Var (Short «v8»)]]];
              Fun «v5»
                (Mat
                   (App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «addprintvals_find_tn_current»); Var (Short «v7»)]; Var (Short «v6»)];
                       Var (Short «v5»)])
                   [(Pcon (SOME (Short «None»)) [],
                     Mat (Var (Short «v5»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                        (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                         Mat
                           (App Opapp
                              [App Opapp
                                 [Var (Long «from_cakeProg» (Short «namespace_nslookup»));
                                  App Opapp
                                    [Var (Short «addprintvals_recordtypetype_namesseldefpp_fixes»); Var (Short «v8»)]];
                               Var (Short «v3»)])
                           [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «Some»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v3»)])])]);
                    (Pcon (SOME (Short «Some»)) [Pvar «v4»],Con (SOME (Short «Some»)) [Var (Short «v4»)])])]))) -/
def addprintvals_get_tn_ok_v : v :=
  Closure (merge_env printingProg_env_21 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v6"))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "option_option_bind_2"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                        Ident («namespace».Short (implode (lit "v6")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "addprintvals_recordtypetype_namesseldefid_map"))),
                        Ident («namespace».Short (implode (lit "v8")))]]],
            Fun (implode (lit "v5"))
              (Mat
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "addprintvals_find_tn_current"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v6")))],
                    Ident («namespace».Short (implode (lit "v5")))])
                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v5"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "None")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                          Mat
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "from_cakeProg"))
                                        («namespace».Short (implode (lit "namespace_nslookup")))),
                                    App Opapp
                                      [Ident
                                          («namespace».Short
                                            (implode (lit "addprintvals_recordtypetype_namesseldefpp_fixes"))),
                                        Ident («namespace».Short (implode (lit "v8")))]],
                                Ident («namespace».Short (implode (lit "v3")))])
                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                                Con (some («namespace».Short (implode (lit "Some"))))
                                  [Ident («namespace».Short (implode (lit "v3")))])])]),
                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v4")))])])])))

/- HOL4: printingProg_env_22 = write «addprintvals_get_tn_ok» addprintvals_get_tn_ok_v printingProg_env_21 -/
def printingProg_env_22 : sem_env v :=
  write (implode (lit "addprintvals_get_tn_ok")) addprintvals_get_tn_ok_v printingProg_env_21

/- HOL4: addprintvals_inf_t_to_ast_t_mono_map_v =
  Recclosure (merge_env printingProg_env_22 (merge_env basis_defProg_env_0 init_env))
    [(«addprintvals_inf_t_to_ast_t_mono»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Mat (Var (Short «v15»))
              [(Pcon (SOME (Long «inferProg» (Short «Infer_tvar_db»))) [Pvar «v1»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «Ast» (Short «Atapp»)))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Long «Ast» (Short «Long»)))
                        [Lit (StrLit «PrettyPrinter»);
                         Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «default_type»)]]]]);
               (Pcon (SOME (Long «inferProg» (Short «Infer_tapp»))) [Pvar «v11»; Pvar «v10»],
                App Opapp
                  [App Opapp
                     [Var (Short «option_option_bind_2»);
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «addprintvals_inf_t_to_ast_t_mono_map»); Var (Short «v13»)];
                            Var (Short «v14»)]; Var (Short «v11»)]];
                   Fun «v9»
                     (If (App (Test Equal IntT) [Var (Short «v10»); Var (Long «inferProg» (Short «tfn_num»))])
                        (Mat (Var (Short «v9»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                             Mat (Var (Short «v6»))
                               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                                 Mat (Var (Short «v4»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Atfun»))) [Var (Short «v7»); Var (Short «v5»)]]);
                                    (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) [])])])])
                        (If (App (Test Equal IntT) [Var (Short «v10»); Var (Long «inferProg» (Short «ttup_num»))])
                           (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Attup»))) [Var (Short «v9»)]])
                           (App Opapp
                              [App Opapp
                                 [Var (Short «option_option_bind_2»);
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «addprintvals_get_tn_ok»); Var (Short «v13»)];
                                        Var (Short «v14»)]; Var (Short «v10»)]];
                               Fun «v8»
                                 (Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Atapp»))) [Var (Short «v9»); Var (Short «v8»)]])])))]);
               (Pcon (SOME (Long «inferProg» (Short «Infer_tuvar»))) [Pvar «v12»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «Ast» (Short «Atapp»)))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Long «Ast» (Short «Long»)))
                        [Lit (StrLit «PrettyPrinter»);
                         Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «default_type»)]]]])])));
     («addprintvals_inf_t_to_ast_t_mono_map»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «addprintvals_inf_t_to_ast_t_mono»); Var (Short «v5»)]; Var (Short «v6»)];
                      Var (Short «v4»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                    Mat
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «addprintvals_inf_t_to_ast_t_mono_map»); Var (Short «v5»)];
                             Var (Short «v6»)]; Var (Short «v3»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                        Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])])))]
    «addprintvals_inf_t_to_ast_t_mono_map» -/
def addprintvals_inf_t_to_ast_t_mono_map_v : v :=
  Recclosure (merge_env printingProg_env_22 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "addprintvals_inf_t_to_ast_t_mono"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Mat (Ident («namespace».Short (implode (lit "v15"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "inferProg"))
                        («namespace».Short (implode (lit "Infer_tvar_db")))))
                    [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Lit (StrLit (implode (lit "PrettyPrinter"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "default_type")))]]]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tapp")))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "option_option_bind_2"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_ast_t_mono_map"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v11")))]],
                      Fun (implode (lit "v9"))
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Ident
                                («namespace».Long (implode (lit "inferProg"))
                                  («namespace».Short (implode (lit "tfn_num"))))])
                          (Mat (Ident («namespace».Short (implode (lit "v9"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Atfun")))))
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Ident («namespace».Short (implode (lit "v5")))]]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                            Con (some («namespace».Short (implode (lit "None")))) [])])])])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v10"))),
                                Ident
                                  («namespace».Long (implode (lit "inferProg"))
                                    («namespace».Short (implode (lit "ttup_num"))))])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Attup")))))
                                  [Ident («namespace».Short (implode (lit "v9")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "option_option_bind_2"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "addprintvals_get_tn_ok"))),
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Ident («namespace».Short (implode (lit "v10")))]],
                                Fun (implode (lit "v8"))
                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Atapp")))))
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          Ident («namespace».Short (implode (lit "v8")))]])])))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tuvar")))))
                    [Pvar (implode (lit "v12"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Lit (StrLit (implode (lit "PrettyPrinter"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "default_type")))]]]])]))),
      (implode (lit "addprintvals_inf_t_to_ast_t_mono_map"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_ast_t_mono"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_ast_t_mono_map"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v3")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])])))]
    (implode (lit "addprintvals_inf_t_to_ast_t_mono_map"))

/- HOL4: addprintvals_inf_t_to_ast_t_mono_v =
  Recclosure (merge_env printingProg_env_22 (merge_env basis_defProg_env_0 init_env))
    [(«addprintvals_inf_t_to_ast_t_mono»,«v13»,
      Fun «v14»
        (Fun «v15»
           (Mat (Var (Short «v15»))
              [(Pcon (SOME (Long «inferProg» (Short «Infer_tvar_db»))) [Pvar «v1»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «Ast» (Short «Atapp»)))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Long «Ast» (Short «Long»)))
                        [Lit (StrLit «PrettyPrinter»);
                         Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «default_type»)]]]]);
               (Pcon (SOME (Long «inferProg» (Short «Infer_tapp»))) [Pvar «v11»; Pvar «v10»],
                App Opapp
                  [App Opapp
                     [Var (Short «option_option_bind_2»);
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «addprintvals_inf_t_to_ast_t_mono_map»); Var (Short «v13»)];
                            Var (Short «v14»)]; Var (Short «v11»)]];
                   Fun «v9»
                     (If (App (Test Equal IntT) [Var (Short «v10»); Var (Long «inferProg» (Short «tfn_num»))])
                        (Mat (Var (Short «v9»))
                           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                            (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
                             Mat (Var (Short «v6»))
                               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                                (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                                 Mat (Var (Short «v4»))
                                   [(Pcon (SOME (Short «[]»)) [],
                                     Con (SOME (Short «Some»))
                                       [Con (SOME (Long «Ast» (Short «Atfun»))) [Var (Short «v7»); Var (Short «v5»)]]);
                                    (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) [])])])])
                        (If (App (Test Equal IntT) [Var (Short «v10»); Var (Long «inferProg» (Short «ttup_num»))])
                           (Con (SOME (Short «Some»)) [Con (SOME (Long «Ast» (Short «Attup»))) [Var (Short «v9»)]])
                           (App Opapp
                              [App Opapp
                                 [Var (Short «option_option_bind_2»);
                                  App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «addprintvals_get_tn_ok»); Var (Short «v13»)];
                                        Var (Short «v14»)]; Var (Short «v10»)]];
                               Fun «v8»
                                 (Con (SOME (Short «Some»))
                                    [Con (SOME (Long «Ast» (Short «Atapp»))) [Var (Short «v9»); Var (Short «v8»)]])])))]);
               (Pcon (SOME (Long «inferProg» (Short «Infer_tuvar»))) [Pvar «v12»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «Ast» (Short «Atapp»)))
                     [Con (SOME (Short «[]»)) [];
                      Con (SOME (Long «Ast» (Short «Long»)))
                        [Lit (StrLit «PrettyPrinter»);
                         Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «default_type»)]]]])])));
     («addprintvals_inf_t_to_ast_t_mono_map»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat
                  (App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «addprintvals_inf_t_to_ast_t_mono»); Var (Short «v5»)]; Var (Short «v6»)];
                      Var (Short «v4»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                    Mat
                      (App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «addprintvals_inf_t_to_ast_t_mono_map»); Var (Short «v5»)];
                             Var (Short «v6»)]; Var (Short «v3»)])
                      [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                        Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])])))]
    «addprintvals_inf_t_to_ast_t_mono» -/
def addprintvals_inf_t_to_ast_t_mono_v : v :=
  Recclosure (merge_env printingProg_env_22 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "addprintvals_inf_t_to_ast_t_mono"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Fun (implode (lit "v15"))
            (Mat (Ident («namespace».Short (implode (lit "v15"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "inferProg"))
                        («namespace».Short (implode (lit "Infer_tvar_db")))))
                    [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Lit (StrLit (implode (lit "PrettyPrinter"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "default_type")))]]]]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tapp")))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "option_option_bind_2"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_ast_t_mono_map"))),
                                      Ident («namespace».Short (implode (lit "v13")))],
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v11")))]],
                      Fun (implode (lit "v9"))
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Ident
                                («namespace».Long (implode (lit "inferProg"))
                                  («namespace».Short (implode (lit "tfn_num"))))])
                          (Mat (Ident («namespace».Short (implode (lit "v9"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "None")))) []),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "None")))) []),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Mat (Ident («namespace».Short (implode (lit "v4"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Some"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Atfun")))))
                                                  [Ident («namespace».Short (implode (lit "v7"))),
                                                    Ident («namespace».Short (implode (lit "v5")))]]),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                            Con (some («namespace».Short (implode (lit "None")))) [])])])])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v10"))),
                                Ident
                                  («namespace».Long (implode (lit "inferProg"))
                                    («namespace».Short (implode (lit "ttup_num"))))])
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Attup")))))
                                  [Ident («namespace».Short (implode (lit "v9")))]])
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "option_option_bind_2"))),
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "addprintvals_get_tn_ok"))),
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v14")))],
                                        Ident («namespace».Short (implode (lit "v10")))]],
                                Fun (implode (lit "v8"))
                                  (Con (some («namespace».Short (implode (lit "Some"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Atapp")))))
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          Ident («namespace».Short (implode (lit "v8")))]])])))]),
                (Pcon
                    (some
                      («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tuvar")))))
                    [Pvar (implode (lit "v12"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Atapp")))))
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                            [Lit (StrLit (implode (lit "PrettyPrinter"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                                [Lit (StrLit (implode (lit "default_type")))]]]])]))),
      (implode (lit "addprintvals_inf_t_to_ast_t_mono_map"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_ast_t_mono"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                        Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_ast_t_mono_map"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Ident («namespace».Short (implode (lit "v6")))],
                              Ident («namespace».Short (implode (lit "v3")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "Some"))))
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]])])])])))]
    (implode (lit "addprintvals_inf_t_to_ast_t_mono"))

/- HOL4: printingProg_env_23 =
  write «addprintvals_inf_t_to_ast_t_mono» addprintvals_inf_t_to_ast_t_mono_v
    (write «addprintvals_inf_t_to_ast_t_mono_map» addprintvals_inf_t_to_ast_t_mono_map_v printingProg_env_22) -/
def printingProg_env_23 : sem_env v :=
  write (implode (lit "addprintvals_inf_t_to_ast_t_mono")) addprintvals_inf_t_to_ast_t_mono_v
    (write (implode (lit "addprintvals_inf_t_to_ast_t_mono_map")) addprintvals_inf_t_to_ast_t_mono_map_v
      printingProg_env_22)

/- HOL4: addprintvals_type_con_name_v =
  Closure (merge_env printingProg_env_23 (merge_env basis_defProg_env_0 init_env)) «v5»
    (Fun «v4»
       (Mat
          (App Opapp
             [App Opapp [Var (Short «sptree_lookup»); Var (Short «v4»)];
              App Opapp [Var (Short «addprintvals_recordtypetype_namesseldefid_map»); Var (Short «v5»)]])
          [(Pcon (SOME (Short «None»)) [],Lit (StrLit «undeclared»));
           (Pcon (SOME (Short «Some»)) [Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon (SOME (Short «[]»)) [],Lit (StrLit «undeclared»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [Var (Short «id_to_n»);
                   App Opapp
                     [Var (Long «List» (Short «last»)); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])) -/
def addprintvals_type_con_name_v : v :=
  Closure (merge_env printingProg_env_23 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v4")))],
            App Opapp
              [Ident («namespace».Short (implode (lit "addprintvals_recordtypetype_namesseldefid_map"))),
                Ident («namespace».Short (implode (lit "v5")))]])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "undeclared")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (StrLit (implode (lit "undeclared")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "id_to_n"))),
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "last")))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]]])])]))

/- HOL4: printingProg_env_24 = write «addprintvals_type_con_name» addprintvals_type_con_name_v printingProg_env_23 -/
def printingProg_env_24 : sem_env v :=
  write (implode (lit "addprintvals_type_con_name")) addprintvals_type_con_name_v printingProg_env_23

/- HOL4: addprintvals_inf_type_to_string_list_v =
  Recclosure (merge_env printingProg_env_24 (merge_env basis_defProg_env_0 init_env))
    [(«addprintvals_inf_type_to_string»,«v19»,
      Fun «v20»
        (Mat (Var (Short «v20»))
           [(Pcon (SOME (Long «inferProg» (Short «Infer_tvar_db»))) [Pvar «v1»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [App Opapp [Var (Long «inferProg» (Short «ty_var_name»)); Var (Short «v1»)];
                      Con (SOME (Short «[]»)) []]]; Lit (IntLit 0)]);
            (Pcon (SOME (Long «inferProg» (Short «Infer_tapp»))) [Pvar «v17»; Pvar «v16»],
             If (App (Test Equal IntT) [Var (Short «v16»); Var (Long «inferProg» (Short «tfn_num»))])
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
                                       [App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 2)];
                                        App Opapp
                                          [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                                           Var (Short «v7»)]];
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit « -> »);
                                        Con (SOME (Short «::»))
                                          [App Opapp
                                             [App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 3)];
                                              App Opapp
                                                [App Opapp
                                                   [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                                                 Var (Short «v5»)]]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 3)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                            Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)])])])])
               (If (App (Test Equal IntT) [Var (Short «v16»); Var (Long «inferProg» (Short «ttup_num»))])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «unit»); Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                       Mat (Var (Short «v10»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                              Var (Short «v11»)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                           Con NONE
                             [App Strcat
                                [App Opapp
                                   [App Opapp [Var (Long «inferProg» (Short «commas_1»)); Lit (StrLit « * »)];
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «map»));
                                          App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 1)]];
                                       App Opapp
                                         [App Opapp
                                            [Var (Short «addprintvals_inf_type_to_string_list»); Var (Short «v19»)];
                                          Var (Short «v17»)]]]]; Lit (IntLit 2)])])])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con NONE
                         [App Opapp
                            [App Opapp [Var (Short «addprintvals_type_con_name»); Var (Short «v19»)]; Var (Short «v16»)];
                          Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                       Mat (Var (Short «v14»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Con NONE
                             [App Strcat
                                [Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 1)];
                                       App Opapp
                                         [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                                          Var (Short «v15»)]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit « »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «addprintvals_type_con_name»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                           Con NONE
                             [App Strcat
                                [App ListAppend
                                   [App ListAppend
                                      [Con (SOME (Short «::»)) [Lit (StrLit «(»); Con (SOME (Short «[]»)) []];
                                       App Opapp
                                         [App Opapp [Var (Long «inferProg» (Short «commas_1»)); Lit (StrLit «,»)];
                                          App Opapp
                                            [App Opapp
                                               [Var (Long «List» (Short «map»));
                                                App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 5)]];
                                             App Opapp
                                               [App Opapp
                                                  [Var (Short «addprintvals_inf_type_to_string_list»);
                                                   Var (Short «v19»)]; Var (Short «v17»)]]]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit «) »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «addprintvals_type_con_name»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)])])])));
            (Pcon (SOME (Long «inferProg» (Short «Infer_tuvar»))) [Pvar «v18»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [Lit (StrLit « »);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v18»)]; Con (SOME (Short «[]»)) []]]];
                Lit (IntLit 0)])]));
     («addprintvals_inf_type_to_string_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp
                  [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp
                  [App Opapp [Var (Short «addprintvals_inf_type_to_string_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «addprintvals_inf_type_to_string_list» -/
def addprintvals_inf_type_to_string_list_v : v :=
  Recclosure (merge_env printingProg_env_24 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "addprintvals_inf_type_to_string"), implode (lit "v19"),
        Fun (implode (lit "v20"))
          (Mat (Ident («namespace».Short (implode (lit "v20"))))
            [(Pcon
                  (some
                    («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tvar_db")))))
                  [Pvar (implode (lit "v1"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "inferProg"))
                                    («namespace».Short (implode (lit "ty_var_name")))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tapp")))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v16"))),
                      Ident
                        («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "tfn_num"))))])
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
                                                      [Ident
                                                          («namespace».Long (implode (lit "inferProg"))
                                                            («namespace».Short (implode (lit "add_parens")))),
                                                        Lit (IntLit (int_of_num 2))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "addprintvals_inf_type_to_string"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v7")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit " -> "))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "inferProg"))
                                                                    («namespace».Short (implode (lit "add_parens")))),
                                                                Lit (IntLit (int_of_num 3))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "addprintvals_inf_type_to_string"))),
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
                        Ident
                          («namespace».Long (implode (lit "inferProg"))
                            («namespace».Short (implode (lit "ttup_num"))))])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none [Lit (StrLit (implode (lit "unit"))), Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "addprintvals_inf_type_to_string"))),
                                        Ident («namespace».Short (implode (lit "v19")))],
                                    Ident («namespace».Short (implode (lit "v11")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                Con none
                                  [App Strcat
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "inferProg"))
                                                    («namespace».Short (implode (lit "commas_1")))),
                                                Lit (StrLit (implode (lit " * ")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "inferProg"))
                                                            («namespace».Short (implode (lit "add_parens")))),
                                                        Lit (IntLit (int_of_num 1))]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "addprintvals_inf_type_to_string_list"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v17")))]]]],
                                    Lit (IntLit (int_of_num 2))])])])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "addprintvals_type_con_name"))),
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
                                                  [Ident
                                                      («namespace».Long (implode (lit "inferProg"))
                                                        («namespace».Short (implode (lit "add_parens")))),
                                                    Lit (IntLit (int_of_num 1))],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "addprintvals_inf_type_to_string"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v15")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit " "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "addprintvals_type_con_name"))),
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
                                                      [Ident
                                                          («namespace».Long (implode (lit "inferProg"))
                                                            («namespace».Short (implode (lit "commas_1")))),
                                                        Lit (StrLit (implode (lit ",")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "inferProg"))
                                                                    («namespace».Short (implode (lit "add_parens")))),
                                                                Lit (IntLit (int_of_num 5))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit "addprintvals_inf_type_to_string_list"))),
                                                                Ident («namespace».Short (implode (lit "v19")))],
                                                            Ident («namespace».Short (implode (lit "v17")))]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit ") "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "addprintvals_type_con_name"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Lit (IntLit (int_of_num 1))])])]))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tuvar")))))
                  [Pvar (implode (lit "v18"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit " "))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Lit (IntLit (int_of_num 0))])])),
      (implode (lit "addprintvals_inf_type_to_string_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "addprintvals_inf_type_to_string"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "addprintvals_inf_type_to_string_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "addprintvals_inf_type_to_string_list"))

/- HOL4: addprintvals_inf_type_to_string_v =
  Recclosure (merge_env printingProg_env_24 (merge_env basis_defProg_env_0 init_env))
    [(«addprintvals_inf_type_to_string»,«v19»,
      Fun «v20»
        (Mat (Var (Short «v20»))
           [(Pcon (SOME (Long «inferProg» (Short «Infer_tvar_db»))) [Pvar «v1»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [App Opapp [Var (Long «inferProg» (Short «ty_var_name»)); Var (Short «v1»)];
                      Con (SOME (Short «[]»)) []]]; Lit (IntLit 0)]);
            (Pcon (SOME (Long «inferProg» (Short «Infer_tapp»))) [Pvar «v17»; Pvar «v16»],
             If (App (Test Equal IntT) [Var (Short «v16»); Var (Long «inferProg» (Short «tfn_num»))])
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
                                       [App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 2)];
                                        App Opapp
                                          [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                                           Var (Short «v7»)]];
                                     Con (SOME (Short «::»))
                                       [Lit (StrLit « -> »);
                                        Con (SOME (Short «::»))
                                          [App Opapp
                                             [App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 3)];
                                              App Opapp
                                                [App Opapp
                                                   [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                                                 Var (Short «v5»)]]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 3)]);
                           (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                            Con NONE [Lit (StrLit «<bad function type>»); Lit (IntLit 0)])])])])
               (If (App (Test Equal IntT) [Var (Short «v16»); Var (Long «inferProg» (Short «ttup_num»))])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (StrLit «unit»); Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                       Mat (Var (Short «v10»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                              Var (Short «v11»)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
                           Con NONE
                             [App Strcat
                                [App Opapp
                                   [App Opapp [Var (Long «inferProg» (Short «commas_1»)); Lit (StrLit « * »)];
                                    App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «map»));
                                          App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 1)]];
                                       App Opapp
                                         [App Opapp
                                            [Var (Short «addprintvals_inf_type_to_string_list»); Var (Short «v19»)];
                                          Var (Short «v17»)]]]]; Lit (IntLit 2)])])])
                  (Mat (Var (Short «v17»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con NONE
                         [App Opapp
                            [App Opapp [Var (Short «addprintvals_type_con_name»); Var (Short «v19»)]; Var (Short «v16»)];
                          Lit (IntLit 0)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                       Mat (Var (Short «v14»))
                         [(Pcon (SOME (Short «[]»)) [],
                           Con NONE
                             [App Strcat
                                [Con (SOME (Short «::»))
                                   [App Opapp
                                      [App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 1)];
                                       App Opapp
                                         [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v19»)];
                                          Var (Short «v15»)]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit « »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «addprintvals_type_con_name»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)]);
                          (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                           Con NONE
                             [App Strcat
                                [App ListAppend
                                   [App ListAppend
                                      [Con (SOME (Short «::»)) [Lit (StrLit «(»); Con (SOME (Short «[]»)) []];
                                       App Opapp
                                         [App Opapp [Var (Long «inferProg» (Short «commas_1»)); Lit (StrLit «,»)];
                                          App Opapp
                                            [App Opapp
                                               [Var (Long «List» (Short «map»));
                                                App Opapp [Var (Long «inferProg» (Short «add_parens»)); Lit (IntLit 5)]];
                                             App Opapp
                                               [App Opapp
                                                  [Var (Short «addprintvals_inf_type_to_string_list»);
                                                   Var (Short «v19»)]; Var (Short «v17»)]]]];
                                    Con (SOME (Short «::»))
                                      [Lit (StrLit «) »);
                                       Con (SOME (Short «::»))
                                         [App Opapp
                                            [App Opapp [Var (Short «addprintvals_type_con_name»); Var (Short «v19»)];
                                             Var (Short «v16»)]; Con (SOME (Short «[]»)) []]]]]; Lit (IntLit 1)])])])));
            (Pcon (SOME (Long «inferProg» (Short «Infer_tuvar»))) [Pvar «v18»],
             Con NONE
               [App Strcat
                  [Con (SOME (Short «::»))
                     [Lit (StrLit « »);
                      Con (SOME (Short «::»))
                        [App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v18»)]; Con (SOME (Short «[]»)) []]]];
                Lit (IntLit 0)])]));
     («addprintvals_inf_type_to_string_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp
                  [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp
                  [App Opapp [Var (Short «addprintvals_inf_type_to_string_list»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «addprintvals_inf_type_to_string» -/
def addprintvals_inf_type_to_string_v : v :=
  Recclosure (merge_env printingProg_env_24 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "addprintvals_inf_type_to_string"), implode (lit "v19"),
        Fun (implode (lit "v20"))
          (Mat (Ident («namespace».Short (implode (lit "v20"))))
            [(Pcon
                  (some
                    («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tvar_db")))))
                  [Pvar (implode (lit "v1"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "inferProg"))
                                    («namespace».Short (implode (lit "ty_var_name")))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Lit (IntLit (int_of_num 0))]),
              (Pcon
                  (some («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tapp")))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v16"))),
                      Ident
                        («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "tfn_num"))))])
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
                                                      [Ident
                                                          («namespace».Long (implode (lit "inferProg"))
                                                            («namespace».Short (implode (lit "add_parens")))),
                                                        Lit (IntLit (int_of_num 2))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "addprintvals_inf_type_to_string"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v7")))]],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Lit (StrLit (implode (lit " -> "))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "inferProg"))
                                                                    («namespace».Short (implode (lit "add_parens")))),
                                                                Lit (IntLit (int_of_num 3))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit "addprintvals_inf_type_to_string"))),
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
                        Ident
                          («namespace».Long (implode (lit "inferProg"))
                            («namespace».Short (implode (lit "ttup_num"))))])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none [Lit (StrLit (implode (lit "unit"))), Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                          Mat (Ident («namespace».Short (implode (lit "v10"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "addprintvals_inf_type_to_string"))),
                                        Ident («namespace».Short (implode (lit "v19")))],
                                    Ident («namespace».Short (implode (lit "v11")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                Con none
                                  [App Strcat
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "inferProg"))
                                                    («namespace».Short (implode (lit "commas_1")))),
                                                Lit (StrLit (implode (lit " * ")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "List"))
                                                        («namespace».Short (implode (lit "map")))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "inferProg"))
                                                            («namespace».Short (implode (lit "add_parens")))),
                                                        Lit (IntLit (int_of_num 1))]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "addprintvals_inf_type_to_string_list"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v17")))]]]],
                                    Lit (IntLit (int_of_num 2))])])])
                    (Mat (Ident («namespace».Short (implode (lit "v17"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "addprintvals_type_con_name"))),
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
                                                  [Ident
                                                      («namespace».Long (implode (lit "inferProg"))
                                                        («namespace».Short (implode (lit "add_parens")))),
                                                    Lit (IntLit (int_of_num 1))],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "addprintvals_inf_type_to_string"))),
                                                        Ident («namespace».Short (implode (lit "v19")))],
                                                    Ident («namespace».Short (implode (lit "v15")))]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit " "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "addprintvals_type_con_name"))),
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
                                                      [Ident
                                                          («namespace».Long (implode (lit "inferProg"))
                                                            («namespace».Short (implode (lit "commas_1")))),
                                                        Lit (StrLit (implode (lit ",")))],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "List"))
                                                                («namespace».Short (implode (lit "map")))),
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "inferProg"))
                                                                    («namespace».Short (implode (lit "add_parens")))),
                                                                Lit (IntLit (int_of_num 5))]],
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit "addprintvals_inf_type_to_string_list"))),
                                                                Ident («namespace».Short (implode (lit "v19")))],
                                                            Ident («namespace».Short (implode (lit "v17")))]]]],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Lit (StrLit (implode (lit ") "))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "addprintvals_type_con_name"))),
                                                            Ident («namespace».Short (implode (lit "v19")))],
                                                        Ident («namespace».Short (implode (lit "v16")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    Lit (IntLit (int_of_num 1))])])]))),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Infer_tuvar")))))
                  [Pvar (implode (lit "v18"))],
                Con none
                  [App Strcat
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Lit (StrLit (implode (lit " "))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "Int"))
                                        («namespace».Short (implode (lit "toString")))),
                                    Ident («namespace».Short (implode (lit "v18")))],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Lit (IntLit (int_of_num 0))])])),
      (implode (lit "addprintvals_inf_type_to_string_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "addprintvals_inf_type_to_string"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "addprintvals_inf_type_to_string_list"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "addprintvals_inf_type_to_string"))

/- HOL4: printingProg_env_25 =
  write «addprintvals_inf_type_to_string» addprintvals_inf_type_to_string_v
    (write «addprintvals_inf_type_to_string_list» addprintvals_inf_type_to_string_list_v printingProg_env_24) -/
def printingProg_env_25 : sem_env v :=
  write (implode (lit "addprintvals_inf_type_to_string")) addprintvals_inf_type_to_string_v
    (write (implode (lit "addprintvals_inf_type_to_string_list")) addprintvals_inf_type_to_string_list_v
      printingProg_env_24)

/- HOL4: addprintvals_inf_t_to_s_v =
  Closure (merge_env printingProg_env_25 (merge_env basis_defProg_env_0 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [Var (Short «fst»);
           App Opapp [App Opapp [Var (Short «addprintvals_inf_type_to_string»); Var (Short «v2»)]; Var (Short «v1»)]])) -/
def addprintvals_inf_t_to_s_v : v :=
  Closure (merge_env printingProg_env_25 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "fst"))),
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "addprintvals_inf_type_to_string"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: printingProg_env_26 = write «addprintvals_inf_t_to_s» addprintvals_inf_t_to_s_v printingProg_env_25 -/
def printingProg_env_26 : sem_env v :=
  write (implode (lit "addprintvals_inf_t_to_s")) addprintvals_inf_t_to_s_v printingProg_env_25

/- HOL4: addprintvals_print_of_val_opts_v =
  Closure (merge_env printingProg_env_26 (merge_env basis_defProg_env_0 init_env)) «v11»
    (Fun «v9»
       (Fun «v10»
          (Mat (Var (Short «v10»))
             [(Pcon NONE [Pvar «v8»; Pvar «v7»],
               Let (SOME «v6») (App Opapp [Var (Short «typedectopp_id_to_str»); Var (Short «v8»)])
                 (Let (SOME «v5»)
                    (Con (SOME (Long «Ast» (Short «Lit»))) [Con (SOME (Long «Ast» (Short «Strlit»))) [Var (Short «v6»)]])
                    (Let (SOME «v4»)
                       (Con (SOME (Long «Ast» (Short «Lit»)))
                          [Con (SOME (Long «Ast» (Short «Strlit»)))
                             [App Opapp
                                [App Opapp [Var (Short «addprintvals_inf_t_to_s»); Var (Short «v9»)]; Var (Short «v7»)]]])
                       (Let (SOME «v3»)
                          (Con (SOME (Long «Ast» (Short «Dlet»)))
                             [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Con (SOME (Long «Ast» (Short «Pany»))) [];
                              Con (SOME (Long «Ast» (Short «App»)))
                                [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                 Con (SOME (Short «::»))
                                   [Con (SOME (Long «Ast» (Short «Ident»)))
                                      [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «print_pp»)]];
                                    Con (SOME (Short «::»))
                                      [App Opapp
                                         [App Opapp
                                            [Var (Short «ast_apps»);
                                             Con (SOME (Long «Ast» (Short «Ident»)))
                                               [Con (SOME (Long «Ast» (Short «Long»)))
                                                  [Lit (StrLit «PrettyPrinter»);
                                                   Con (SOME (Long «Ast» (Short «Short»)))
                                                     [Lit (StrLit «val_hidden_type»)]]]];
                                          Con (SOME (Short «::»))
                                            [Var (Short «v5»);
                                             Con (SOME (Short «::»)) [Var (Short «v4»); Con (SOME (Short «[]»)) []]]];
                                       Con (SOME (Short «[]»)) []]]]])
                          (Let (SOME «v1»)
                             (Mat
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «addprintvals_inf_t_to_ast_t_mono»); Var (Short «v11»)];
                                       Var (Short «v9»)]; Var (Short «v7»)])
                                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                                 (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                                  Con (SOME (Short «::»))
                                    [Con (SOME (Long «Ast» (Short «Dlet»)))
                                       [Con (SOME (Long «Ast» (Short «Nolocs»))) [];
                                        Con (SOME (Long «Ast» (Short «Pany»))) [];
                                        Con (SOME (Long «Ast» (Short «App»)))
                                          [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                                           Con (SOME (Short «::»))
                                             [Con (SOME (Long «Ast» (Short «Ident»)))
                                                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «print_pp»)]];
                                              Con (SOME (Short «::»))
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «ast_apps»);
                                                       Con (SOME (Long «Ast» (Short «Ident»)))
                                                         [Con (SOME (Long «Ast» (Short «Long»)))
                                                            [Lit (StrLit «PrettyPrinter»);
                                                             Con (SOME (Long «Ast» (Short «Short»)))
                                                               [Lit (StrLit «val_eq»)]]]];
                                                    Con (SOME (Short «::»))
                                                      [Var (Short «v5»);
                                                       Con (SOME (Short «::»))
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «typedectopp_pp_of_ast_t»);
                                                                App Opapp
                                                                  [Var
                                                                     (Short
                                                                        «addprintvals_recordtypetype_namesseldefpp_fixes»);
                                                                   Var (Short «v9»)]]; Var (Short «v2»)];
                                                          Con (SOME (Short «::»))
                                                            [Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v8»)];
                                                             Con (SOME (Short «::»))
                                                               [Var (Short «v4»); Con (SOME (Short «[]»)) []]]]]];
                                                 Con (SOME (Short «[]»)) []]]]]; Con (SOME (Short «[]»)) []])])
                             (Con NONE
                                [Var (Short «v6»);
                                 App ListAppend
                                   [Var (Short «v1»);
                                    Con (SOME (Short «::»)) [Var (Short «v3»); Con (SOME (Short «[]»)) []]]]))))))]))) -/
def addprintvals_print_of_val_opts_v : v :=
  Closure (merge_env printingProg_env_26 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v11"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v10"))
        (Mat (Ident («namespace».Short (implode (lit "v10"))))
          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
              Let (some (implode (lit "v6")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "typedectopp_id_to_str"))),
                    Ident («namespace».Short (implode (lit "v8")))])
                (Let (some (implode (lit "v5")))
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                        [Ident («namespace».Short (implode (lit "v6")))]])
                  (Let (some (implode (lit "v4")))
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_s"))),
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Ident («namespace».Short (implode (lit "v7")))]]])
                    (Let (some (implode (lit "v3")))
                      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                        [Con
                            (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                            [],
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany")))))
                            [],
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
                                        [Lit (StrLit (implode (lit "print_pp")))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "ast_apps"))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Ident")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Long")))))
                                                    [Lit (StrLit (implode (lit "PrettyPrinter"))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "Ast"))
                                                            («namespace».Short (implode (lit "Short")))))
                                                        [Lit (StrLit (implode (lit "val_hidden_type")))]]]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v5"))),
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]]]])
                      (Let (some (implode (lit "v1")))
                        (Mat
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "addprintvals_inf_t_to_ast_t_mono"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "[]")))) []),
                            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Dlet")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Nolocs")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Pany")))))
                                        [],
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
                                                    [Lit (StrLit (implode (lit "print_pp")))]],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "ast_apps"))),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Ident")))))
                                                            [Con
                                                                (some
                                                                  («namespace».Long (implode (lit "Ast"))
                                                                    («namespace».Short (implode (lit "Long")))))
                                                                [Lit (StrLit (implode (lit "PrettyPrinter"))),
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Short")))))
                                                                    [Lit (StrLit (implode (lit "val_eq")))]]]],
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v5"))),
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "typedectopp_pp_of_ast_t"))),
                                                                      App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode
                                                                                (lit
                                                                                  "addprintvals_recordtypetype_namesseldefpp_fixes"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v9")))]],
                                                                  Ident («namespace».Short (implode (lit "v2")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "Ast"))
                                                                        («namespace».Short (implode (lit "Ident")))))
                                                                    [Ident («namespace».Short (implode (lit "v8")))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v4"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]],
                                                  Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []])])
                        (Con none
                          [Ident («namespace».Short (implode (lit "v6"))),
                            App ListAppend
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v3"))),
                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]))))))])))

/- HOL4: printingProg_env_27 =
  write «addprintvals_print_of_val_opts» addprintvals_print_of_val_opts_v printingProg_env_26 -/
def printingProg_env_27 : sem_env v :=
  write (implode (lit "addprintvals_print_of_val_opts")) addprintvals_print_of_val_opts_v printingProg_env_26

/- HOL4: addprintvals_nscontents_v =
  Recclosure (merge_env printingProg_env_27 (merge_env basis_defProg_env_0 init_env))
    [(«addprintvals_nscontents»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v5»; Pvar «v4»],
          App ListAppend
            [App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v3»
                     (Mat (Var (Short «v3»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          Con NONE [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]; Var (Short «v1»)])])];
                Var (Short «v5»)]; App Opapp [Var (Short «addprintvals_nsscontents»); Var (Short «v4»)]])]);
     («addprintvals_nsscontents»,«v8»,
      Mat (Var (Short «v8»))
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
                                [Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v5»); Var (Short «v2»)];
                                 Var (Short «v1»)])])];
                    App Opapp [Var (Short «addprintvals_nscontents»); Var (Short «v4»)]];
                 App Opapp [Var (Short «addprintvals_nsscontents»); Var (Short «v6»)]])])])] «addprintvals_nscontents» -/
def addprintvals_nscontents_v : v :=
  Recclosure (merge_env printingProg_env_27 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "addprintvals_nscontents"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              App ListAppend
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v3"))
                            (Mat (Ident («namespace».Short (implode (lit "v3"))))
                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v1")))])])],
                      Ident («namespace».Short (implode (lit "v5")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "addprintvals_nsscontents"))),
                      Ident («namespace».Short (implode (lit "v4")))]])]),
      (implode (lit "addprintvals_nsscontents"), implode (lit "v8"),
        Mat (Ident («namespace».Short (implode (lit "v8"))))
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
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v3"))
                                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Long")))))
                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v1")))])])],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "addprintvals_nscontents"))),
                                Ident («namespace».Short (implode (lit "v4")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "addprintvals_nsscontents"))),
                            Ident («namespace».Short (implode (lit "v6")))]])])])]
    (implode (lit "addprintvals_nscontents"))

/- HOL4: addprintvals_nsscontents_v =
  Recclosure (merge_env printingProg_env_27 (merge_env basis_defProg_env_0 init_env))
    [(«addprintvals_nscontents»,«v6»,
      Mat (Var (Short «v6»))
        [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v5»; Pvar «v4»],
          App ListAppend
            [App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v3»
                     (Mat (Var (Short «v3»))
                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                          Con NONE [Con (SOME (Long «Ast» (Short «Short»))) [Var (Short «v2»)]; Var (Short «v1»)])])];
                Var (Short «v5»)]; App Opapp [Var (Short «addprintvals_nsscontents»); Var (Short «v4»)]])]);
     («addprintvals_nsscontents»,«v8»,
      Mat (Var (Short «v8»))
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
                                [Con (SOME (Long «Ast» (Short «Long»))) [Var (Short «v5»); Var (Short «v2»)];
                                 Var (Short «v1»)])])];
                    App Opapp [Var (Short «addprintvals_nscontents»); Var (Short «v4»)]];
                 App Opapp [Var (Short «addprintvals_nsscontents»); Var (Short «v6»)]])])])] «addprintvals_nsscontents» -/
def addprintvals_nsscontents_v : v :=
  Recclosure (merge_env printingProg_env_27 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "addprintvals_nscontents"), implode (lit "v6"),
        Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              App ListAppend
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v3"))
                            (Mat (Ident («namespace».Short (implode (lit "v3"))))
                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  Con none
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Short")))))
                                        [Ident («namespace».Short (implode (lit "v2")))],
                                      Ident («namespace».Short (implode (lit "v1")))])])],
                      Ident («namespace».Short (implode (lit "v5")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "addprintvals_nsscontents"))),
                      Ident («namespace».Short (implode (lit "v4")))]])]),
      (implode (lit "addprintvals_nsscontents"), implode (lit "v8"),
        Mat (Ident («namespace».Short (implode (lit "v8"))))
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
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Fun (implode (lit "v3"))
                                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con none
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Long")))))
                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v1")))])])],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "addprintvals_nscontents"))),
                                Ident («namespace».Short (implode (lit "v4")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "addprintvals_nsscontents"))),
                            Ident («namespace».Short (implode (lit "v6")))]])])])]
    (implode (lit "addprintvals_nsscontents"))

/- HOL4: printingProg_env_28 =
  write «addprintvals_nscontents» addprintvals_nscontents_v
    (write «addprintvals_nsscontents» addprintvals_nsscontents_v printingProg_env_27) -/
def printingProg_env_28 : sem_env v :=
  write (implode (lit "addprintvals_nscontents")) addprintvals_nscontents_v
    (write (implode (lit "addprintvals_nsscontents")) addprintvals_nsscontents_v printingProg_env_27)

/- HOL4: addprintvals_t_info_id_v =
  Closure (merge_env printingProg_env_28 (merge_env basis_defProg_env_0 init_env)) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon NONE [Pvar «v7»; Pvar «v6»],
         Mat (Var (Short «v6»))
           [(Pcon (SOME (Long «inferProg» (Short «Tvar»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «inferProg» (Short «Tvar_db»))) [Pvar «v2»],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Long «inferProg» (Short «Tapp»))) [Pvar «v5»; Pvar «v4»],
             If
               (App Equality
                  [Var (Short «v5»);
                   App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»));
                         Fun «v3» (Con (SOME (Long «inferProg» (Short «Tvar»))) [Var (Short «v3»)])]; Var (Short «v7»)]])
               (Con (SOME (Short «Some»)) [Var (Short «v4»)]) (Con (SOME (Short «None»)) []))])]) -/
def addprintvals_t_info_id_v : v :=
  Closure (merge_env printingProg_env_28 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Tvar")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Tvar_db")))))
                  [Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Long (implode (lit "inferProg")) («namespace».Short (implode (lit "Tapp")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                If
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v5"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Fun (implode (lit "v3"))
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "inferProg"))
                                      («namespace».Short (implode (lit "Tvar")))))
                                  [Ident («namespace».Short (implode (lit "v3")))])],
                          Ident («namespace».Short (implode (lit "v7")))]])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v4")))])
                  (Con (some («namespace».Short (implode (lit "None")))) []))])])

/- HOL4: printingProg_env_29 = write «addprintvals_t_info_id» addprintvals_t_info_id_v printingProg_env_28 -/
def printingProg_env_29 : sem_env v :=
  write (implode (lit "addprintvals_t_info_id")) addprintvals_t_info_id_v printingProg_env_28

/- HOL4: addprintvals_add_type_name_v =
  Closure (merge_env printingProg_env_29 (merge_env basis_defProg_env_0 init_env)) «v5»
    (Fun «v3»
       (Fun «v4»
          (Let (SOME «v1»)
             (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v3»)]; Var (Short «v4»)])
                [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «[]»)) []);
                 (Pcon (SOME (Short «Some»)) [Pvar «v2»],Var (Short «v2»))])
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v3»)];
                    Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v1»)]]; Var (Short «v4»)])))) -/
def addprintvals_add_type_name_v : v :=
  Closure (merge_env printingProg_env_29 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Let (some (implode (lit "v1")))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v4")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                Ident («namespace».Short (implode (lit "v2"))))])
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                      Ident («namespace».Short (implode (lit "v3")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v1")))]],
              Ident («namespace».Short (implode (lit "v4")))]))))

/- HOL4: printingProg_env_30 = write «addprintvals_add_type_name» addprintvals_add_type_name_v printingProg_env_29 -/
def printingProg_env_30 : sem_env v :=
  write (implode (lit "addprintvals_add_type_name")) addprintvals_add_type_name_v printingProg_env_29

/- HOL4: addprintvals_update_type_names_v =
  Closure (merge_env printingProg_env_30 (merge_env basis_defProg_env_0 init_env)) «v10»
    (Fun «v11»
       (Let (SOME «v6»)
          (App Opapp
             [App Opapp
                [Var (Long «List» (Short «map»));
                 Fun «v9»
                   (Mat (Var (Short «v9»))
                      [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                        Con NONE [Var (Short «v8»); App Opapp [Var (Short «addprintvals_t_info_id»); Var (Short «v7»)]])])];
              App Opapp
                [Var (Short «addprintvals_nscontents»);
                 App Opapp [Var (Long «inferProg» (Short «recordtypeinf_envseldefinf_t»)); Var (Short «v10»)]]])
          (App Opapp
             [App Opapp
                [Var (Short «addprintvals_recordtypetype_namesseldefid_map_fupd»);
                 App Opapp
                   [Var (Short «const»);
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «foldr»));
                             Fun «v5»
                               (Mat (Var (Short «v5»))
                                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                    Fun «v2»
                                      (Mat (Var (Short «v3»))
                                         [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
                                          (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                                           App Opapp
                                             [App Opapp
                                                [App Opapp [Var (Short «addprintvals_add_type_name»); Var (Short «v4»)];
                                                 Var (Short «v1»)]; Var (Short «v2»)])]))])];
                          App Opapp [Var (Short «addprintvals_recordtypetype_namesseldefid_map»); Var (Short «v11»)]];
                       Var (Short «v6»)]]]; Var (Short «v11»)]))) -/
def addprintvals_update_type_names_v : v :=
  Closure (merge_env printingProg_env_30 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Let (some (implode (lit "v6")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                Fun (implode (lit "v9"))
                  (Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Con none
                          [Ident («namespace».Short (implode (lit "v8"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "addprintvals_t_info_id"))),
                                Ident («namespace».Short (implode (lit "v7")))]])])],
            App Opapp
              [Ident («namespace».Short (implode (lit "addprintvals_nscontents"))),
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "inferProg"))
                        («namespace».Short (implode (lit "recordtypeinf_envseldefinf_t")))),
                    Ident («namespace».Short (implode (lit "v10")))]]])
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "addprintvals_recordtypetype_namesseldefid_map_fupd"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "const"))),
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                                Fun (implode (lit "v5"))
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Fun (implode (lit "v2"))
                                          (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Ident («namespace».Short (implode (lit "v2")))),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v1"))],
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "addprintvals_add_type_name"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                    Ident («namespace».Short (implode (lit "v2")))])]))])],
                            App Opapp
                              [Ident
                                  («namespace».Short (implode (lit "addprintvals_recordtypetype_namesseldefid_map"))),
                                Ident («namespace».Short (implode (lit "v11")))]],
                        Ident («namespace».Short (implode (lit "v6")))]]],
            Ident («namespace».Short (implode (lit "v11")))])))

/- HOL4: printingProg_env_31 =
  write «addprintvals_update_type_names» addprintvals_update_type_names_v printingProg_env_30 -/
def printingProg_env_31 : sem_env v :=
  write (implode (lit "addprintvals_update_type_names")) addprintvals_update_type_names_v printingProg_env_30

/- HOL4: addprintvals_val_prints_v =
  Closure (merge_env printingProg_env_31 (merge_env basis_defProg_env_0 init_env)) «v9»
    (Fun «v8»
       (Fun «v7»
          (Let (SOME «v6»)
             (App Opapp [App Opapp [Var (Short «addprintvals_update_type_names»); Var (Short «v7»)]; Var (Short «v9»)])
             (Let (SOME «v5»)
                (App Opapp
                   [App Opapp [Var (Long «inferProg» (Short «extend_dec_ienv»)); Var (Short «v7»)]; Var (Short «v8»)])
                (Let (SOME «v1»)
                   (App Opapp
                      [App Opapp
                         [Var (Long «List» (Short «map»));
                          App Opapp
                            [App Opapp [Var (Short «addprintvals_print_of_val_opts»); Var (Short «v5»)];
                             Var (Short «v6»)]];
                       App Opapp
                         [App Opapp
                            [Var (Long «List» (Short «map»));
                             Fun «v4»
                               (Mat (Var (Short «v4»))
                                  [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                    Con NONE [Var (Short «v3»); App Opapp [Var (Short «snd»); Var (Short «v2»)]])])];
                          App Opapp
                            [Var (Long «List» (Short «rev»));
                             App Opapp
                               [Var (Short «addprintvals_nscontents»);
                                App Opapp
                                  [Var (Long «inferProg» (Short «ns_nub»));
                                   App Opapp
                                     [Var (Long «inferProg» (Short «recordtypeinf_envseldefinf_v»)); Var (Short «v7»)]]]]]])
                   (Con NONE [Var (Short «v1»); Var (Short «v6»)])))))) -/
def addprintvals_val_prints_v : v :=
  Closure (merge_env printingProg_env_31 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v7"))
        (Let (some (implode (lit "v6")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "addprintvals_update_type_names"))),
                  Ident («namespace».Short (implode (lit "v7")))],
              Ident («namespace».Short (implode (lit "v9")))])
          (Let (some (implode (lit "v5")))
            (App Opapp
              [App Opapp
                  [Ident
                      («namespace».Long (implode (lit "inferProg"))
                        («namespace».Short (implode (lit "extend_dec_ienv")))),
                    Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v8")))])
            (Let (some (implode (lit "v1")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "addprintvals_print_of_val_opts"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v6")))]],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v4"))
                            (Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "snd"))),
                                          Ident («namespace».Short (implode (lit "v2")))]])])],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "addprintvals_nscontents"))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "inferProg"))
                                      («namespace».Short (implode (lit "ns_nub")))),
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "inferProg"))
                                          («namespace».Short (implode (lit "recordtypeinf_envseldefinf_v")))),
                                      Ident («namespace».Short (implode (lit "v7")))]]]]]])
              (Con none
                [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v6")))]))))))

/- HOL4: printingProg_env_32 = write «addprintvals_val_prints» addprintvals_val_prints_v printingProg_env_31 -/
def printingProg_env_32 : sem_env v :=
  write (implode (lit "addprintvals_val_prints")) addprintvals_val_prints_v printingProg_env_31

/- HOL4: printtweaks_print_failure_message_v =
  Closure (merge_env printingProg_env_32 (merge_env basis_defProg_env_0 init_env)) «v1»
    (Con (SOME (Long «Ast» (Short «Dlet»)))
       [Con (SOME (Long «Ast» (Short «Nolocs»))) []; Con (SOME (Long «Ast» (Short «Pany»))) [];
        Con (SOME (Long «Ast» (Short «App»)))
          [Con (SOME (Long «Ast» (Short «Opapp»))) [];
           Con (SOME (Short «::»))
             [Con (SOME (Long «Ast» (Short «Ident»)))
                [Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «print_pp»)]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «Ast» (Short «App»)))
                   [Con (SOME (Long «Ast» (Short «Opapp»))) [];
                    Con (SOME (Short «::»))
                      [Con (SOME (Long «Ast» (Short «Ident»)))
                         [Con (SOME (Long «Ast» (Short «Long»)))
                            [Lit (StrLit «PrettyPrinter»);
                             Con (SOME (Long «Ast» (Short «Short»))) [Lit (StrLit «failure_message»)]]];
                       Con (SOME (Short «::»))
                         [Con (SOME (Long «Ast» (Short «Lit»)))
                            [Con (SOME (Long «Ast» (Short «Strlit»))) [Var (Short «v1»)]]; Con (SOME (Short «[]»)) []]]];
                 Con (SOME (Short «[]»)) []]]]]) -/
def printtweaks_print_failure_message_v : v :=
  Closure (merge_env printingProg_env_32 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
          [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                      [Lit (StrLit (implode (lit "print_pp")))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                                  [Lit (StrLit (implode (lit "PrettyPrinter"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Short")))))
                                      [Lit (StrLit (implode (lit "failure_message")))]]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Strlit")))))
                                      [Ident («namespace».Short (implode (lit "v1")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]]])

/- HOL4: printingProg_env_33 =
  write «printtweaks_print_failure_message» printtweaks_print_failure_message_v printingProg_env_32 -/
def printingProg_env_33 : sem_env v :=
  write (implode (lit "printtweaks_print_failure_message")) printtweaks_print_failure_message_v printingProg_env_32

/- HOL4: printtweaks_add_err_message_v =
  Closure (merge_env printingProg_env_33 (merge_env basis_defProg_env_0 init_env)) «v9»
    (Fun «v11»
       (Fun «v10»
          (Let (SOME «v8») (Var (Short «v10»))
             (Mat (Var (Short «v8»))
                [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                  Let (SOME «v5»)
                    (Con (SOME (Short «::»))
                       [App Opapp [Var (Short «printtweaks_print_failure_message»); Var (Short «v9»)];
                        Con (SOME (Short «[]»)) []])
                    (Mat
                       (App Opapp
                          [App Opapp
                             [App Opapp [Var (Long «inferProg» (Short «infer_ds»)); Var (Short «v7»)]; Var (Short «v5»)];
                           Var (Short «v6»)])
                       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                         Mat (Var (Short «v4»))
                           [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
                             Con NONE
                               [App ListAppend [Var (Short «v5»); Var (Short «v11»)];
                                Con NONE
                                  [App Opapp
                                     [App Opapp [Var (Long «inferProg» (Short «extend_dec_ienv»)); Var (Short «v1»)];
                                      Var (Short «v7»)]; Var (Short «v3»)]]);
                            (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
                             Con NONE [Var (Short «v11»); Con NONE [Var (Short «v7»); Var (Short «v6»)]])])]))])))) -/
def printtweaks_add_err_message_v : v :=
  Closure (merge_env printingProg_env_33 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v11"))
      (Fun (implode (lit "v10"))
        (Let (some (implode (lit "v8"))) (Ident («namespace».Short (implode (lit "v10"))))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "printtweaks_print_failure_message"))),
                          Ident («namespace».Short (implode (lit "v9")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []])
                  (Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "inferProg"))
                                    («namespace».Short (implode (lit "infer_ds")))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v6")))])
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v4"))))
                          [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v1"))],
                              Con none
                                [App ListAppend
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Con none
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "inferProg"))
                                                  («namespace».Short (implode (lit "extend_dec_ienv")))),
                                              Ident («namespace».Short (implode (lit "v1")))],
                                          Ident («namespace».Short (implode (lit "v7")))],
                                      Ident («namespace».Short (implode (lit "v3")))]]),
                            (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v2"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v11"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Ident («namespace».Short (implode (lit "v6")))]])])]))]))))

/- HOL4: printingProg_env_34 = write «printtweaks_add_err_message» printtweaks_add_err_message_v printingProg_env_33 -/
def printingProg_env_34 : sem_env v :=
  write (implode (lit "printtweaks_add_err_message")) printtweaks_add_err_message_v printingProg_env_33

/- HOL4: printtweaks_add_print_from_opts_v =
  Recclosure (merge_env printingProg_env_34 (merge_env basis_defProg_env_0 init_env))
    [(«printtweaks_add_print_from_opts»,«v17»,
      Fun «v19»
        (Fun «v18»
           (Mat (Var (Short «v19»))
              [(Pcon (SOME (Short «[]»)) [],
                Mat (Var (Short «v18»))
                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «printtweaks_add_err_message»);
                             App Opapp
                               [App Opapp
                                  [Var (Long «String» (Short «strcat»)); Lit (StrLit «exhausted print options for »)];
                                Var (Short «v17»)]]; Var (Short «v2»)]; Var (Short «v1»)])]);
               (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
                Mat (Var (Short «v18»))
                  [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                    Let (SOME «v12») (Var (Short «v13»))
                      (Mat (Var (Short «v12»))
                         [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                           Mat
                             (App Opapp
                                [App Opapp
                                   [App Opapp [Var (Long «inferProg» (Short «infer_ds»)); Var (Short «v11»)];
                                    Con (SOME (Short «::»)) [Var (Short «v16»); Con (SOME (Short «[]»)) []]];
                                 Var (Short «v10»)])
                             [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                               Mat (Var (Short «v9»))
                                 [(Pcon (SOME (Short «M_success»)) [Pvar «v3»],
                                   Con NONE
                                     [Con (SOME (Short «::»)) [Var (Short «v16»); Var (Short «v14»)];
                                      Con NONE
                                        [App Opapp
                                           [App Opapp
                                              [Var (Long «inferProg» (Short «extend_dec_ienv»)); Var (Short «v3»)];
                                            Var (Short «v11»)]; Var (Short «v8»)]]);
                                  (Pcon (SOME (Short «M_failure»)) [Pvar «v7»],
                                   Let (SOME «v6»)
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «printtweaks_add_err_message»);
                                               App Opapp
                                                 [App Opapp
                                                    [Var (Long «String» (Short «strcat»));
                                                     Lit (StrLit «adding val pretty-print: »)];
                                                  App Opapp [Var (Short «snd»); Var (Short «v7»)]]]; Var (Short «v14»)];
                                         Var (Short «v13»)])
                                     (Mat (Var (Short «v6»))
                                        [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                          App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [Var (Short «printtweaks_add_print_from_opts»); Var (Short «v17»)];
                                                Var (Short «v15»)]; Con NONE [Var (Short «v5»); Var (Short «v4»)]])]))])])]))])])))]
    «printtweaks_add_print_from_opts» -/
def printtweaks_add_print_from_opts_v : v :=
  Recclosure (merge_env printingProg_env_34 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "printtweaks_add_print_from_opts"), implode (lit "v17"),
        Fun (implode (lit "v19"))
          (Fun (implode (lit "v18"))
            (Mat (Ident («namespace».Short (implode (lit "v19"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Mat (Ident («namespace».Short (implode (lit "v18"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "printtweaks_add_err_message"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "String"))
                                                («namespace».Short (implode (lit "strcat")))),
                                            Lit (StrLit (implode (lit "exhausted print options for ")))],
                                        Ident («namespace».Short (implode (lit "v17")))]],
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))])]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  Mat (Ident («namespace».Short (implode (lit "v18"))))
                    [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                        Let (some (implode (lit "v12"))) (Ident («namespace».Short (implode (lit "v13"))))
                          (Mat (Ident («namespace».Short (implode (lit "v12"))))
                            [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                Mat
                                  (App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "inferProg"))
                                                  («namespace».Short (implode (lit "infer_ds")))),
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v16"))),
                                              Con (some («namespace».Short (implode (lit "[]")))) []]],
                                      Ident («namespace».Short (implode (lit "v10")))])
                                  [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                      Mat (Ident («namespace».Short (implode (lit "v9"))))
                                        [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                              [Pvar (implode (lit "v3"))],
                                            Con none
                                              [Con (some («namespace».Short (implode (lit "::"))))
                                                  [Ident («namespace».Short (implode (lit "v16"))),
                                                    Ident («namespace».Short (implode (lit "v14")))],
                                                Con none
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Long (implode (lit "inferProg"))
                                                                («namespace».Short (implode (lit "extend_dec_ienv")))),
                                                            Ident («namespace».Short (implode (lit "v3")))],
                                                        Ident («namespace».Short (implode (lit "v11")))],
                                                    Ident («namespace».Short (implode (lit "v8")))]]),
                                          (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                              [Pvar (implode (lit "v7"))],
                                            Let (some (implode (lit "v6")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "printtweaks_add_err_message"))),
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "String"))
                                                                      («namespace».Short (implode (lit "strcat")))),
                                                                  Lit
                                                                    (StrLit
                                                                      (implode (lit "adding val pretty-print: ")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "snd"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))]]],
                                                      Ident («namespace».Short (implode (lit "v14")))],
                                                  Ident («namespace».Short (implode (lit "v13")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                                [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                    App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "printtweaks_add_print_from_opts"))),
                                                                Ident («namespace».Short (implode (lit "v17")))],
                                                            Ident («namespace».Short (implode (lit "v15")))],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v5"))),
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "v4")))]])]))])])]))])])))]
    (implode (lit "printtweaks_add_print_from_opts"))

/- HOL4: printingProg_env_35 =
  write «printtweaks_add_print_from_opts» printtweaks_add_print_from_opts_v printingProg_env_34 -/
def printingProg_env_35 : sem_env v :=
  write (implode (lit "printtweaks_add_print_from_opts")) printtweaks_add_print_from_opts_v printingProg_env_34

/- HOL4: printtweaks_add_prints_from_opts_v =
  Recclosure (merge_env printingProg_env_35 (merge_env basis_defProg_env_0 init_env))
    [(«printtweaks_add_prints_from_opts»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 App Opapp
                   [App Opapp [Var (Short «printtweaks_add_prints_from_opts»); Var (Short «v3»)];
                    App Opapp
                      [App Opapp
                         [App Opapp [Var (Short «printtweaks_add_print_from_opts»); Var (Short «v2»)]; Var (Short «v1»)];
                       Var (Short «v6»)]])])]))] «printtweaks_add_prints_from_opts» -/
def printtweaks_add_prints_from_opts_v : v :=
  Recclosure (merge_env printingProg_env_35 (merge_env basis_defProg_env_0 init_env))
    [(implode (lit "printtweaks_add_prints_from_opts"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v6")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "printtweaks_add_prints_from_opts"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "printtweaks_add_print_from_opts"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v6")))]])])]))]
    (implode (lit "printtweaks_add_prints_from_opts"))

/- HOL4: printingProg_env_36 =
  write «printtweaks_add_prints_from_opts» printtweaks_add_prints_from_opts_v printingProg_env_35 -/
def printingProg_env_36 : sem_env v :=
  write (implode (lit "printtweaks_add_prints_from_opts")) printtweaks_add_prints_from_opts_v printingProg_env_35

/- HOL4: printtweaks_add_print_features_v =
  Closure (merge_env printingProg_env_36 (merge_env basis_defProg_env_0 init_env)) «v26»
    (Fun «v25»
       (Let (SOME «v24») (Var (Short «v26»))
          (Mat (Var (Short «v24»))
             [(Pcon NONE [Pvar «v23»; Pvar «v22»],
               Mat (Var (Short «v22»))
                 [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                   Let (SOME «v19»)
                     (App Opapp
                        [App Opapp
                           [Var (Short «typedectopp_add_pp_decs»);
                            App Opapp [Var (Short «addprintvals_recordtypetype_namesseldefpp_fixes»); Var (Short «v23»)]];
                         Var (Short «v25»)])
                     (Mat
                        (App Opapp
                           [App Opapp
                              [App Opapp [Var (Long «inferProg» (Short «infer_ds»)); Var (Short «v21»)];
                               Var (Short «v19»)];
                            Con (SOME (Long «inferProg» (Short «Recordtypeinfer_st»)))
                              [Lit (IntLit 0); Var (Short «fempty_1»); Var (Short «v20»)]])
                        [(Pcon NONE [Pvar «v18»; Pvar «v17»],
                          Mat (Var (Short «v18»))
                            [(Pcon (SOME (Short «M_success»)) [Pvar «v8»],
                              Let (SOME «v7»)
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Short «addprintvals_val_prints»); Var (Short «v23»)];
                                       Var (Short «v21»)]; Var (Short «v8»)])
                                (Mat (Var (Short «v7»))
                                   [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                     Let (SOME «v4»)
                                       (App Opapp
                                          [App Opapp
                                             [Var (Long «inferProg» (Short «extend_dec_ienv»)); Var (Short «v8»)];
                                           Var (Short «v21»)])
                                       (Let (SOME «v3»)
                                          (App Opapp
                                             [App Opapp
                                                [Var (Short «printtweaks_add_prints_from_opts»); Var (Short «v6»)];
                                              Con NONE
                                                [Con (SOME (Short «[]»)) [];
                                                 Con NONE [Var (Short «v4»); Var (Short «v17»)]]])
                                          (Mat (Var (Short «v3»))
                                             [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                               Con (SOME (Short «M_success»))
                                                 [Con NONE
                                                    [App ListAppend
                                                       [Var (Short «v19»);
                                                        App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v2»)]];
                                                     Con NONE [Var (Short «v5»); Var (Short «v1»)]]])])))]));
                             (Pcon (SOME (Short «M_failure»)) [Pvar «v16»],
                              Mat
                                (App Opapp
                                   [App Opapp
                                      [App Opapp [Var (Long «inferProg» (Short «infer_ds»)); Var (Short «v21»)];
                                       Var (Short «v25»)];
                                    Con (SOME (Long «inferProg» (Short «Recordtypeinfer_st»)))
                                      [Lit (IntLit 0); Var (Short «fempty_1»); Var (Short «v20»)]])
                                [(Pcon NONE [Pvar «v15»; Pvar «v14»],
                                  Mat (Var (Short «v15»))
                                    [(Pcon (SOME (Short «M_success»)) [Pvar «v12»],
                                      Let (SOME «v11»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «printtweaks_add_err_message»);
                                                  App Opapp
                                                    [App Opapp
                                                       [Var (Long «String» (Short «strcat»));
                                                        Lit (StrLit «adding type pp funs: »)];
                                                     App Opapp [Var (Short «snd»); Var (Short «v16»)]]];
                                               Con (SOME (Short «[]»)) []];
                                            Con NONE
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Long «inferProg» (Short «extend_dec_ienv»));
                                                     Var (Short «v12»)]; Var (Short «v21»)]; Var (Short «v14»)]])
                                        (Mat (Var (Short «v11»))
                                           [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                             Con (SOME (Short «M_success»))
                                               [Con NONE
                                                  [App ListAppend
                                                     [Var (Short «v25»);
                                                      App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v10»)]];
                                                   Con NONE [Var (Short «v23»); Var (Short «v9»)]]])]));
                                     (Pcon (SOME (Short «M_failure»)) [Pvar «v13»],
                                      Con (SOME (Short «M_failure»)) [Var (Short «v13»)])])])])]))])]))) -/
def printtweaks_add_print_features_v : v :=
  Closure (merge_env printingProg_env_36 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v26"))
    (Fun (implode (lit "v25"))
      (Let (some (implode (lit "v24"))) (Ident («namespace».Short (implode (lit "v26"))))
        (Mat (Ident («namespace».Short (implode (lit "v24"))))
          [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
              Mat (Ident («namespace».Short (implode (lit "v22"))))
                [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                    Let (some (implode (lit "v19")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "typedectopp_add_pp_decs"))),
                              App Opapp
                                [Ident
                                    («namespace».Short
                                      (implode (lit "addprintvals_recordtypetype_namesseldefpp_fixes"))),
                                  Ident («namespace».Short (implode (lit "v23")))]],
                          Ident («namespace».Short (implode (lit "v25")))])
                      (Mat
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "inferProg"))
                                        («namespace».Short (implode (lit "infer_ds")))),
                                    Ident («namespace».Short (implode (lit "v21")))],
                                Ident («namespace».Short (implode (lit "v19")))],
                            Con
                              (some
                                («namespace».Long (implode (lit "inferProg"))
                                  («namespace».Short (implode (lit "Recordtypeinfer_st")))))
                              [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "fempty_1"))),
                                Ident («namespace».Short (implode (lit "v20")))]])
                        [(Pcon none [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                            Mat (Ident («namespace».Short (implode (lit "v18"))))
                              [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v8"))],
                                  Let (some (implode (lit "v7")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "addprintvals_val_prints"))),
                                                Ident («namespace».Short (implode (lit "v23")))],
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v8")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                          Let (some (implode (lit "v4")))
                                            (App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "inferProg"))
                                                        («namespace».Short (implode (lit "extend_dec_ienv")))),
                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                Ident («namespace».Short (implode (lit "v21")))])
                                            (Let (some (implode (lit "v3")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "printtweaks_add_prints_from_opts"))),
                                                      Ident («namespace».Short (implode (lit "v6")))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident («namespace».Short (implode (lit "v17")))]]])
                                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con (some («namespace».Short (implode (lit "M_success"))))
                                                      [Con none
                                                          [App ListAppend
                                                              [Ident («namespace».Short (implode (lit "v19"))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "rev")))),
                                                                    Ident («namespace».Short (implode (lit "v2")))]],
                                                            Con none
                                                              [Ident («namespace».Short (implode (lit "v5"))),
                                                                Ident
                                                                  («namespace».Short (implode (lit "v1")))]]])])))])),
                                (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                    [Pvar (implode (lit "v16"))],
                                  Mat
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "inferProg"))
                                                    («namespace».Short (implode (lit "infer_ds")))),
                                                Ident («namespace».Short (implode (lit "v21")))],
                                            Ident («namespace».Short (implode (lit "v25")))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "inferProg"))
                                              («namespace».Short (implode (lit "Recordtypeinfer_st")))))
                                          [Lit (IntLit (int_of_num 0)),
                                            Ident («namespace».Short (implode (lit "fempty_1"))),
                                            Ident («namespace».Short (implode (lit "v20")))]])
                                    [(Pcon none [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                                          [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                                [Pvar (implode (lit "v12"))],
                                              Let (some (implode (lit "v11")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "printtweaks_add_err_message"))),
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "String"))
                                                                        («namespace».Short (implode (lit "strcat")))),
                                                                    Lit
                                                                      (StrLit (implode (lit "adding type pp funs: ")))],
                                                                App Opapp
                                                                  [Ident («namespace».Short (implode (lit "snd"))),
                                                                    Ident («namespace».Short (implode (lit "v16")))]]],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "inferProg"))
                                                                    («namespace».Short
                                                                      (implode (lit "extend_dec_ienv")))),
                                                                Ident («namespace».Short (implode (lit "v12")))],
                                                            Ident («namespace».Short (implode (lit "v21")))],
                                                        Ident («namespace».Short (implode (lit "v14")))]])
                                                (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                  [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                      Con (some («namespace».Short (implode (lit "M_success"))))
                                                        [Con none
                                                            [App ListAppend
                                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "rev")))),
                                                                      Ident («namespace».Short (implode (lit "v10")))]],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v23"))),
                                                                  Ident («namespace».Short (implode (lit "v9")))]]])])),
                                            (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                                [Pvar (implode (lit "v13"))],
                                              Con (some («namespace».Short (implode (lit "M_failure"))))
                                                [Ident («namespace».Short (implode (lit "v13")))])])])])]))])])))

/- HOL4: printingProg_env_37 =
  write «printtweaks_add_print_features» printtweaks_add_print_features_v printingProg_env_36 -/
def printingProg_env_37 : sem_env v :=
  write (implode (lit "printtweaks_add_print_features")) printtweaks_add_print_features_v printingProg_env_36

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def printtweaks_read_next_dec_v : v := (HOL.Aux.specPick fun x => LIST_TYPE DEC_TYPE read_next_dec x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env printingProg_env_37 (merge_env basis_defProg_env_0 init_env))
          (Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs"))))) [],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                        [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Opderef")))))
                                [],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ident")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "Ast"))
                                            («namespace».Short (implode (lit "Long")))))
                                        [Lit (StrLit (implode (lit "Repl"))),
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Short")))))
                                            [Lit (StrLit (implode (lit "readNextString")))]]],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                                [Con (some («namespace».Short (implode (lit "None")))) [],
                                  Con (some («namespace».Short (implode (lit "[]")))) []],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
              Con (some («namespace».Short (implode (lit "[]")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Short (implode (lit "::"))))
              [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Nolocs")))))
                      [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                          [],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Opderef")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Ident")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Long")))))
                                          [Lit (StrLit (implode (lit "Repl"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Short")))))
                                              [Lit (StrLit (implode (lit "readNextString")))]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Con")))))
                                  [Con (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                Con (some («namespace».Short (implode (lit "[]")))) []]) →
          refs' = [])).val

/- HOL4: printingProg_env_38 = write «printtweaks_read_next_dec» printtweaks_read_next_dec_v printingProg_env_37 -/
def printingProg_env_38 : sem_env v :=
  write (implode (lit "printtweaks_read_next_dec")) printtweaks_read_next_dec_v printingProg_env_37

/- HOL4: printtweaks_add_print_then_read_v =
  Closure (merge_env printingProg_env_38 (merge_env basis_defProg_env_0 init_env)) «v14»
    (Fun «v13»
       (Mat (App Opapp [App Opapp [Var (Short «printtweaks_add_print_features»); Var (Short «v14»)]; Var (Short «v13»)])
          [(Pcon (SOME (Short «M_success»)) [Pvar «v11»],
            Mat (Var (Short «v11»))
              [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v9»))
                  [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                    Mat (Var (Short «v7»))
                      [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                        Mat
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Long «inferProg» (Short «infer_ds»)); Var (Short «v6»)];
                                 Var (Short «printtweaks_read_next_dec»)]; Var (Short «v5»)])
                          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                            Mat (Var (Short «v4»))
                              [(Pcon (SOME (Short «M_success»)) [Pvar «v1»],
                                Con (SOME (Short «M_success»))
                                  [Con NONE
                                     [App ListAppend [Var (Short «v10»); Var (Short «printtweaks_read_next_dec»)];
                                      Con NONE
                                        [Var (Short «v8»);
                                         Con NONE
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Long «inferProg» (Short «extend_dec_ienv»)); Var (Short «v1»)];
                                               Var (Short «v6»)];
                                            App Opapp
                                              [Var (Long «inferProg» (Short «recordtypeinfer_stseldefnext_id»));
                                               Var (Short «v3»)]]]]]);
                               (Pcon (SOME (Short «M_failure»)) [Pvar «v2»],
                                Con (SOME (Short «M_failure»)) [Var (Short «v2»)])])])])])]);
           (Pcon (SOME (Short «M_failure»)) [Pvar «v12»],Con (SOME (Short «M_failure»)) [Var (Short «v12»)])])) -/
def printtweaks_add_print_then_read_v : v :=
  Closure (merge_env printingProg_env_38 (merge_env basis_defProg_env_0 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v13"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "printtweaks_add_print_features"))),
                Ident («namespace».Short (implode (lit "v14")))],
            Ident («namespace».Short (implode (lit "v13")))])
        [(Pcon (some («namespace».Short (implode (lit "M_success")))) [Pvar (implode (lit "v11"))],
            Mat (Ident («namespace».Short (implode (lit "v11"))))
              [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Mat (Ident («namespace».Short (implode (lit "v7"))))
                          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                              Mat
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "inferProg"))
                                                («namespace».Short (implode (lit "infer_ds")))),
                                            Ident («namespace».Short (implode (lit "v6")))],
                                        Ident («namespace».Short (implode (lit "printtweaks_read_next_dec")))],
                                    Ident («namespace».Short (implode (lit "v5")))])
                                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                    Mat (Ident («namespace».Short (implode (lit "v4"))))
                                      [(Pcon (some («namespace».Short (implode (lit "M_success"))))
                                            [Pvar (implode (lit "v1"))],
                                          Con (some («namespace».Short (implode (lit "M_success"))))
                                            [Con none
                                                [App ListAppend
                                                    [Ident («namespace».Short (implode (lit "v10"))),
                                                      Ident
                                                        («namespace».Short
                                                          (implode (lit "printtweaks_read_next_dec")))],
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v8"))),
                                                      Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "inferProg"))
                                                                      («namespace».Short
                                                                        (implode (lit "extend_dec_ienv")))),
                                                                  Ident («namespace».Short (implode (lit "v1")))],
                                                              Ident («namespace».Short (implode (lit "v6")))],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "inferProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "recordtypeinfer_stseldefnext_id")))),
                                                              Ident («namespace».Short (implode (lit "v3")))]]]]]),
                                        (Pcon (some («namespace».Short (implode (lit "M_failure"))))
                                            [Pvar (implode (lit "v2"))],
                                          Con (some («namespace».Short (implode (lit "M_failure"))))
                                            [Ident («namespace».Short (implode (lit "v2")))])])])])])]),
          (Pcon (some («namespace».Short (implode (lit "M_failure")))) [Pvar (implode (lit "v12"))],
            Con (some («namespace».Short (implode (lit "M_failure"))))
              [Ident («namespace».Short (implode (lit "v12")))])]))

/- HOL4: printingProg_env_39 =
  write «printtweaks_add_print_then_read» printtweaks_add_print_then_read_v printingProg_env_38 -/
def printingProg_env_39 : sem_env v :=
  write (implode (lit "printtweaks_add_print_then_read")) printtweaks_add_print_then_read_v printingProg_env_38

/- HOL4: ∀v9 v11 v10.
    printtweaks_add_err_message_side v9 v11 v10 ⇔ ∀v7 v6. v10 = (v7,v6) ⇒ infer_ds_side v7 [print_failure_message v9] v6 -/
def printtweaks_add_err_message_side (v9 : mlstring) (v11 : List dec) (v10 : inf_env × infer_st) : Prop :=
  ∀ (v7 : inf_env) (v6 : infer_st), v10 = (v7, v6) → infer_ds_side v7 [print_failure_message v9] v6

/- HOL4: ∀a0 a1 a2.
    printtweaks_add_print_from_opts_side a0 a1 a2 ⇔
    ∀x13_v16_ x12_v15_.
      (a1 = [] ⇒
       ∀x2_v2_ x1_v1_.
         a2 = (x2_v2_,x1_v1_) ⇒ printtweaks_add_err_message_side («exhausted print options for » ^ a0) x2_v2_ x1_v1_) ∧
      (a1 = x13_v16_::x12_v15_ ⇒
       ∀x11_v14_ x10_v13_.
         a2 = (x11_v14_,x10_v13_) ⇒
         ∀x9_v11_ x8_v10_.
           x10_v13_ = (x9_v11_,x8_v10_) ⇒
           ∀x7_v9_ x6_v8_.
             infer_ds_side x9_v11_ [x13_v16_] x8_v10_ ∧
             (infer_ds x9_v11_ [x13_v16_] x8_v10_ = (x7_v9_,x6_v8_) ⇒
              ∀x5_v7_.
                x7_v9_ = M_failure x5_v7_ ⇒
                printtweaks_add_err_message_side («adding val pretty-print: » ^ SND x5_v7_) x11_v14_ x10_v13_ ∧
                ∀x4_v5_ x3_v4_.
                  add_err_message («adding val pretty-print: » ^ SND x5_v7_) x11_v14_ x10_v13_ = (x4_v5_,x3_v4_) ⇒
                  T ∧ printtweaks_add_print_from_opts_side a0 x12_v15_ (x4_v5_,x3_v4_))) -/
def printtweaks_add_print_from_opts_side (a0 : mlstring) (a1 : List dec) (a2 : List dec × inf_env × infer_st) : Prop :=
  ∀ (x13_v16_ : dec) (x12_v15_ : List dec),
    (a1 = [] →
        ∀ (x2_v2_ : List dec) (x1_v1_ : inf_env × infer_st),
          a2 = (x2_v2_, x1_v1_) →
            printtweaks_add_err_message_side (strcat (implode (lit "exhausted print options for ")) a0) x2_v2_ x1_v1_) ∧
      (a1 = x13_v16_ :: x12_v15_ →
        ∀ (x11_v14_ : List dec) (x10_v13_ : inf_env × infer_st),
          a2 = (x11_v14_, x10_v13_) →
            ∀ (x9_v11_ : inf_env) (x8_v10_ : infer_st),
              x10_v13_ = (x9_v11_, x8_v10_) →
                ∀ (x7_v9_ : exc inf_env (Option locs × mlstring)) (x6_v8_ : infer_st),
                  infer_ds_side x9_v11_ [x13_v16_] x8_v10_ ∧
                    (infer_ds x9_v11_ [x13_v16_] x8_v10_ = (x7_v9_, x6_v8_) →
                      ∀ (x5_v7_ : Option locs × mlstring),
                        x7_v9_ = M_failure x5_v7_ →
                          printtweaks_add_err_message_side
                              (strcat (implode (lit "adding val pretty-print: ")) (Prod.snd x5_v7_)) x11_v14_ x10_v13_ ∧
                            ∀ (x4_v5_ : List dec) (x3_v4_ : inf_env × infer_st),
                              add_err_message (strcat (implode (lit "adding val pretty-print: ")) (Prod.snd x5_v7_))
                                    x11_v14_ x10_v13_ =
                                  (x4_v5_, x3_v4_) →
                                True ∧ printtweaks_add_print_from_opts_side a0 x12_v15_ (x4_v5_, x3_v4_)))

/- HOL4: ∀a0 a1.
    printtweaks_add_prints_from_opts_side a0 a1 ⇔
    ∀x4_v4_ x3_v3_.
      a0 = x4_v4_::x3_v3_ ⇒
      ∀x2_v2_ x1_v1_.
        x4_v4_ = (x2_v2_,x1_v1_) ⇒
        (T ∧ printtweaks_add_print_from_opts_side x2_v2_ x1_v1_ a1) ∧
        printtweaks_add_prints_from_opts_side x3_v3_ (add_print_from_opts x2_v2_ x1_v1_ a1) -/
def printtweaks_add_prints_from_opts_side (a0 : List (mlstring × List dec)) (a1 : List dec × inf_env × infer_st) : Prop :=
  ∀ (x4_v4_ : mlstring × List dec) (x3_v3_ : List (mlstring × List dec)),
    a0 = x4_v4_ :: x3_v3_ →
      ∀ (x2_v2_ : mlstring) (x1_v1_ : List dec),
        x4_v4_ = (x2_v2_, x1_v1_) →
          (True ∧ printtweaks_add_print_from_opts_side x2_v2_ x1_v1_ a1) ∧
            printtweaks_add_prints_from_opts_side x3_v3_ (add_print_from_opts x2_v2_ x1_v1_ a1)

/- HOL4: printingProg_env_40 = write_mod «printingProg» printingProg_env_39 basis_defProg_env_0 -/
def printingProg_env_40 : sem_env v :=
  write_mod (implode (lit "printingProg")) printingProg_env_39 basis_defProg_env_0

/- HOL4: ∀x_2_x1_1_ x_1_x1_2_ v.
    ADDPRINTVALS_TYPE_NAMES_TYPE (type_names x_2_x1_1_ x_1_x1_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Recordtypetype_names» 183 0)) [v1_1; v1_2] ∧
      SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) x_2_x1_1_ v1_1 ∧
      NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) x_1_x1_2_ v1_2 -/
def ADDPRINTVALS_TYPE_NAMES_TYPE : type_names → semanticPrimitives.v → Prop
  | { id_map := x_2_x1_1_, pp_fixes := x_1_x1_2_ }, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Recordtypetype_names")) 183 0)) [v1_1, v1_2] ∧
        SPTREE_SPT_TYPE (LIST_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) x_2_x1_1_ v1_1 ∧
          NAMESPACE_NAMESPACE_TYPE STRING_TYPE STRING_TYPE (OPTION_TYPE (ID_TYPE STRING_TYPE STRING_TYPE)) x_1_x1_2_ v1_2

end printingProg
