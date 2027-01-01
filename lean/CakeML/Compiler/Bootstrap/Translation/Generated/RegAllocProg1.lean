import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Characteristic.CfHeapsBase
import CakeML.Compiler.Backend.RegAlloc.LinearScan
import CakeML.Compiler.Backend.RegAlloc.RegAlloc
import CakeML.Compiler.Backend.Semantics.StackSem
import CakeML.Compiler.Backend.Semantics.WordSem
import CakeML.Compiler.Bootstrap.Translation.FromStackProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.RegAllocProg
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
import CakeML.Prelude.SetSep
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
import CakeML.Translator.Monadic.MlMonadTranslator
import CakeML.Translator.Monadic.MlMonadTranslatorBase
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.FromStackProg5
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace reg_allocProg
open HOL
open ast (Aalloc Alength Andalso App Arith Asub Atapp Aupdate BoolT Compare Con Equality Fun Geq Gt Handle Ident If IntLit IntT Leq Let Letrec ListAppend Lit Log Lt Mat Opapp Opassign Opderef Opref Orelse Pcon Pvar RoundDown Test arith ast_t div_round exp lop op opb pat prim_type test)
open cfHeapsBase (heap_part)
open from_stackProg (from_stackProg_env_99)
open hol_baseProg (SPTREE_SPT_TYPE)
open linear_scan (Reads Writes bijection_state find_bijection_init i_linear_scan_hidden_state linear_scan_hidden_state linear_scan_state live_tree)
open ml_monad_translator (handle_all)
open ml_monad_translatorBase (ARRAY_REL REF_REL)
open ml_prog (eval_rel init_env merge_env write write_cons)
open ml_translator (BOOL CHAR INT LIST_TYPE NUM PAIR_TYPE UNIT_TYPE build_state no_change_refs)
open mlstring (implode mlstring)
open reg_alloc (Atemp Delta Fail Fixed IRC Set Simple Stemp Subscript algorithm clash_tree ira_state ra_state state_exn tag)
open semanticPrimitives (Closure Conv ExnStamp Recclosure TypeStamp sem_env stamp state store_v v)
open set_sep (STAR)
open std_prelude (OPTION_TYPE)

/- HOL4: foldl_1_v =
  Recclosure (merge_env from_stackProg_env_99 init_env)
    [(«foldl_1»,«v4»,
      Fun «v3»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «foldl_1»); Var (Short «v4»)];
                      App Opapp [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»)]]; Var (Short «v1»)])])))]
    «foldl_1» -/
def foldl_1_v : v :=
  Recclosure (merge_env from_stackProg_env_99 init_env)
    [(implode (lit "foldl_1"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v3")))),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "foldl_1"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])])))]
    (implode (lit "foldl_1"))

/- HOL4: reg_allocProg_env = write «foldl_1» foldl_1_v from_stackProg_env_99 -/
def reg_allocProg_env : sem_env v := write (implode (lit "foldl_1")) foldl_1_v from_stackProg_env_99

/- HOL4: foldi_v =
  Recclosure (merge_env reg_allocProg_env init_env)
    [(«foldi»,«v9»,
      Fun «v10»
        (Fun «v12»
           (Fun «v11»
              (Mat (Var (Short «v11»))
                 [(Pcon (SOME (Short «Ln»)) [],Var (Short «v12»));
                  (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «v9»); Var (Short «v10»)]; Var (Short «v1»)]; Var (Short «v12»)]);
                  (Pcon (SOME (Short «Bn»)) [Pvar «v4»; Pvar «v3»],
                   Let (SOME «v2») (App Opapp [Var (Long «from_labProg» (Short «sptree_lrnext»)); Var (Short «v10»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «foldi»); Var (Short «v9»)];
                               App (Arith Add IntT) [Var (Short «v10»); Var (Short «v2»)]];
                            App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «foldi»); Var (Short «v9»)];
                                     App (Arith Add IntT)
                                       [Var (Short «v10»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v2»)]]];
                                  Var (Short «v12»)]; Var (Short «v4»)]]; Var (Short «v3»)]));
                  (Pcon (SOME (Short «Bs»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                   Let (SOME «v5») (App Opapp [Var (Long «from_labProg» (Short «sptree_lrnext»)); Var (Short «v10»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «foldi»); Var (Short «v9»)];
                               App (Arith Add IntT) [Var (Short «v10»); Var (Short «v5»)]];
                            App Opapp
                              [App Opapp [App Opapp [Var (Short «v9»); Var (Short «v10»)]; Var (Short «v7»)];
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «foldi»); Var (Short «v9»)];
                                        App (Arith Add IntT)
                                          [Var (Short «v10»); App (Arith Mul IntT) [Lit (IntLit 2); Var (Short «v5»)]]];
                                     Var (Short «v12»)]; Var (Short «v8»)]]]; Var (Short «v6»)]))]))))] «foldi» -/
def foldi_v : v :=
  Recclosure (merge_env reg_allocProg_env init_env)
    [(implode (lit "foldi"), implode (lit "v9"),
        Fun (implode (lit "v10"))
          (Fun (implode (lit "v12"))
            (Fun (implode (lit "v11"))
              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                    Ident («namespace».Short (implode (lit "v12")))),
                  (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v12")))]),
                  (Pcon (some («namespace».Short (implode (lit "Bn"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Let (some (implode (lit "v2")))
                      (App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "sptree_lrnext")))),
                          Ident («namespace».Short (implode (lit "v10")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "foldi"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v2")))]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "foldi"))),
                                              Ident («namespace».Short (implode (lit "v9")))],
                                          App (Arith ast.Add IntT)
                                            [Ident («namespace».Short (implode (lit "v10"))),
                                              App (Arith ast.Mul IntT)
                                                [Lit (IntLit (int_of_num 2)),
                                                  Ident («namespace».Short (implode (lit "v2")))]]],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Ident («namespace».Short (implode (lit "v3")))])),
                  (Pcon (some («namespace».Short (implode (lit "Bs"))))
                      [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    Let (some (implode (lit "v5")))
                      (App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "sptree_lrnext")))),
                          Ident («namespace».Short (implode (lit "v10")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "foldi"))),
                                      Ident («namespace».Short (implode (lit "v9")))],
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v10"))),
                                      Ident («namespace».Short (implode (lit "v5")))]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Ident («namespace».Short (implode (lit "v7")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "foldi"))),
                                                  Ident («namespace».Short (implode (lit "v9")))],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v10"))),
                                                  App (Arith ast.Mul IntT)
                                                    [Lit (IntLit (int_of_num 2)),
                                                      Ident («namespace».Short (implode (lit "v5")))]]],
                                          Ident («namespace».Short (implode (lit "v12")))],
                                      Ident («namespace».Short (implode (lit "v8")))]]],
                          Ident («namespace».Short (implode (lit "v6")))]))]))))]
    (implode (lit "foldi"))

/- HOL4: reg_allocProg_env_0 = write «foldi» foldi_v reg_allocProg_env -/
def reg_allocProg_env_0 : sem_env v := write (implode (lit "foldi")) foldi_v reg_allocProg_env

/- HOL4: toalist_v =
  Closure (merge_env reg_allocProg_env_0 init_env) «v4_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «foldi»);
                 Fun «v3»
                   (Fun «v2»
                      (Fun «v1»
                         (Con (SOME (Short «::»)) [Con NONE [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v1»)])))];
              Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]; Var (Short «v4_x_»)]) -/
def toalist_v : v :=
  Closure (merge_env reg_allocProg_env_0 init_env) (implode (lit "v4_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "foldi"))),
                    Fun (implode (lit "v3"))
                      (Fun (implode (lit "v2"))
                        (Fun (implode (lit "v1"))
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v1")))])))],
                Lit (IntLit (int_of_num 0))],
            Con (some («namespace».Short (implode (lit "[]")))) []],
        Ident («namespace».Short (implode (lit "v4_x_")))])

/- HOL4: reg_allocProg_env_1 = write «toalist» toalist_v reg_allocProg_env_0 -/
def reg_allocProg_env_1 : sem_env v := write (implode (lit "toalist")) toalist_v reg_allocProg_env_0

/- HOL4: delete_1_v =
  Recclosure (merge_env reg_allocProg_env_1 init_env)
    [(«delete_1»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Con (SOME (Short «Ln»)) [])
               (Con (SOME (Short «Ls»)) [Var (Short «v1»)]));
            (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
             If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
               (Con (SOME (Short «Bn»)) [Var (Short «v3»); Var (Short «v2»)])
               (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                  (App Opapp
                     [App Opapp
                        [Var (Short «sptree_mk_bn»);
                         App Opapp
                           [App Opapp
                              [Var (Short «delete_1»);
                               App (Arith (Div RoundDown) IntT)
                                 [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v3»)]];
                      Var (Short «v2»)])
                  (App Opapp
                     [App Opapp [Var (Short «sptree_mk_bn»); Var (Short «v3»)];
                      App Opapp
                        [App Opapp
                           [Var (Short «delete_1»);
                            App (Arith (Div RoundDown) IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v2»)]])));
            (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
             If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
               (Con (SOME (Short «Bn»)) [Var (Short «v6»); Var (Short «v4»)])
               (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                  (App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «sptree_mk_bs»);
                            App Opapp
                              [App Opapp
                                 [Var (Short «delete_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v6»)]];
                         Var (Short «v5»)]; Var (Short «v4»)])
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «sptree_mk_bs»); Var (Short «v6»)]; Var (Short «v5»)];
                      App Opapp
                        [App Opapp
                           [Var (Short «delete_1»);
                            App (Arith (Div RoundDown) IntT)
                              [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                    (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v4»)]])))]))] «delete_1» -/
def delete_1_v : v :=
  Recclosure (merge_env reg_allocProg_env_1 init_env)
    [(implode (lit "delete_1"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "Ln")))) [])
                  (Con (some («namespace».Short (implode (lit "Ls"))))
                    [Ident («namespace».Short (implode (lit "v1")))])),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "Bn"))))
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "even"))),
                        Ident («namespace».Short (implode (lit "v7")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "delete_1"))),
                                    App (Arith (ast.Div RoundDown) IntT)
                                      [Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k"))))),
                                        Lit (IntLit (int_of_num 2))]],
                                Ident («namespace».Short (implode (lit "v3")))]],
                        Ident («namespace».Short (implode (lit "v2")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                App (Arith (ast.Div RoundDown) IntT)
                                  [Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                                    Lit (IntLit (int_of_num 2))]],
                            Ident («namespace».Short (implode (lit "v2")))]]))),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "Bn"))))
                    [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v4")))])
                  (If
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "even"))),
                        Ident («namespace».Short (implode (lit "v7")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "delete_1"))),
                                        App (Arith (ast.Div RoundDown) IntT)
                                          [Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v7"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k"))))),
                                            Lit (IntLit (int_of_num 2))]],
                                    Ident («namespace».Short (implode (lit "v6")))]],
                            Ident («namespace».Short (implode (lit "v5")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                Ident («namespace».Short (implode (lit "v6")))],
                            Ident («namespace».Short (implode (lit "v5")))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "delete_1"))),
                                App (Arith (ast.Div RoundDown) IntT)
                                  [Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                                    Lit (IntLit (int_of_num 2))]],
                            Ident («namespace».Short (implode (lit "v4")))]])))]))]
    (implode (lit "delete_1"))

/- HOL4: reg_allocProg_env_2 = write «delete_1» delete_1_v reg_allocProg_env_1 -/
def reg_allocProg_env_2 : sem_env v := write (implode (lit "delete_1")) delete_1_v reg_allocProg_env_1

/- HOL4: union_1_v =
  Recclosure (merge_env reg_allocProg_env_2 init_env)
    [(«union_1»,«v25»,
      Fun «v26»
        (Mat (Var (Short «v25»))
           [(Pcon (SOME (Short «Ln»)) [],Var (Short «v26»));
            (Pcon (SOME (Short «Ls»)) [Pvar «v7»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ls»)) [Var (Short «v7»)]);
                (Pcon (SOME (Short «Ls»)) [Pvar «v1»],Con (SOME (Short «Ls»)) [Var (Short «v7»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
                 Con (SOME (Short «Bs»)) [Var (Short «v3»); Var (Short «v7»); Var (Short «v2»)]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                 Con (SOME (Short «Bs»)) [Var (Short «v6»); Var (Short «v7»); Var (Short «v4»)])]);
            (Pcon (SOME (Short «Bn»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Bn»)) [Var (Short «v15»); Var (Short «v14»)]);
                (Pcon (SOME (Short «Ls»)) [Pvar «v8»],
                 Con (SOME (Short «Bs»)) [Var (Short «v15»); Var (Short «v8»); Var (Short «v14»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v10»; Pvar «v9»],
                 Con (SOME (Short «Bn»))
                   [App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v15»)]; Var (Short «v10»)];
                    App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v14»)]; Var (Short «v9»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 Con (SOME (Short «Bs»))
                   [App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v15»)]; Var (Short «v13»)];
                    Var (Short «v12»);
                    App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v14»)]; Var (Short «v11»)]])]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],
                 Con (SOME (Short «Bs»)) [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»)]);
                (Pcon (SOME (Short «Ls»)) [Pvar «v16»],
                 Con (SOME (Short «Bs»)) [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v18»; Pvar «v17»],
                 Con (SOME (Short «Bs»))
                   [App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v24»)]; Var (Short «v18»)];
                    Var (Short «v23»);
                    App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v22»)]; Var (Short «v17»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                 Con (SOME (Short «Bs»))
                   [App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v24»)]; Var (Short «v21»)];
                    Var (Short «v23»);
                    App Opapp [App Opapp [Var (Short «union_1»); Var (Short «v22»)]; Var (Short «v19»)]])])]))]
    «union_1» -/
def union_1_v : v :=
  Recclosure (merge_env reg_allocProg_env_2 init_env)
    [(implode (lit "union_1"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Mat (Ident («namespace».Short (implode (lit "v25"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [], Ident («namespace».Short (implode (lit "v26")))),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))]),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v7"))),
                          Ident («namespace».Short (implode (lit "v2")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v7"))),
                          Ident («namespace».Short (implode (lit "v4")))])]),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v8"))],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Ident («namespace».Short (implode (lit "v8"))),
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v15")))],
                              Ident («namespace».Short (implode (lit "v10")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v9")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v15")))],
                              Ident («namespace».Short (implode (lit "v13")))],
                          Ident («namespace».Short (implode (lit "v12"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v11")))]])]),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v24"))),
                          Ident («namespace».Short (implode (lit "v23"))),
                          Ident («namespace».Short (implode (lit "v22")))]),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v16"))],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v24"))),
                          Ident («namespace».Short (implode (lit "v23"))),
                          Ident («namespace».Short (implode (lit "v22")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v18")))],
                          Ident («namespace».Short (implode (lit "v23"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v17")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v24")))],
                              Ident («namespace».Short (implode (lit "v21")))],
                          Ident («namespace».Short (implode (lit "v23"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "union_1"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v19")))]])])]))]
    (implode (lit "union_1"))

/- HOL4: reg_allocProg_env_3 = write «union_1» union_1_v reg_allocProg_env_2 -/
def reg_allocProg_env_3 : sem_env v := write (implode (lit "union_1")) union_1_v reg_allocProg_env_2

/- HOL4: reg_allocProg_env_4 =
  write_cons «Stemp» (0,TypeStamp «Stemp» 135 2)
    (write_cons «Atemp» (0,TypeStamp «Atemp» 135 1)
       (write_cons «Fixed» (1,TypeStamp «Fixed» 135 0) reg_allocProg_env_3)) -/
def reg_allocProg_env_4 : sem_env v :=
  write_cons (implode (lit "Stemp")) (0, TypeStamp (implode (lit "Stemp")) 135 2)
    (write_cons (implode (lit "Atemp")) (0, TypeStamp (implode (lit "Atemp")) 135 1)
      (write_cons (implode (lit "Fixed")) (1, TypeStamp (implode (lit "Fixed")) 135 0) reg_allocProg_env_3))

/- HOL4: reg_allocProg_env_5 =
  write_cons «Seq» (2,TypeStamp «Seq» 136 3)
    (write_cons «Branch» (3,TypeStamp «Branch» 136 2)
       (write_cons «Set» (1,TypeStamp «Set» 136 1)
          (write_cons «Delta» (2,TypeStamp «Delta» 136 0) reg_allocProg_env_4))) -/
def reg_allocProg_env_5 : sem_env v :=
  write_cons (implode (lit "Seq")) (2, TypeStamp (implode (lit "Seq")) 136 3)
    (write_cons (implode (lit "Branch")) (3, TypeStamp (implode (lit "Branch")) 136 2)
      (write_cons (implode (lit "Set")) (1, TypeStamp (implode (lit "Set")) 136 1)
        (write_cons (implode (lit "Delta")) (2, TypeStamp (implode (lit "Delta")) 136 0) reg_allocProg_env_4)))

/- HOL4: reg_allocProg_env_6 =
  write_cons «Irc» (0,TypeStamp «Irc» 137 1) (write_cons «Simple» (0,TypeStamp «Simple» 137 0) reg_allocProg_env_5) -/
def reg_allocProg_env_6 : sem_env v :=
  write_cons (implode (lit "Irc")) (0, TypeStamp (implode (lit "Irc")) 137 1)
    (write_cons (implode (lit "Simple")) (0, TypeStamp (implode (lit "Simple")) 137 0) reg_allocProg_env_5)

/- HOL4: reg_allocProg_env_7 =
  write_cons «Fail_1» (LENGTH [Atapp [Atapp [] (Short «char»)] (Short «list»)],ExnStamp 15) reg_allocProg_env_6 -/
def reg_allocProg_env_7 : sem_env v :=
  write_cons (implode (lit "Fail_1"))
    (LENGTH [Atapp [Atapp [] («namespace».Short (implode (lit "char")))] («namespace».Short (implode (lit "list")))],
      ExnStamp 15)
    reg_allocProg_env_6

/- HOL4: list_remap_v =
  Recclosure (merge_env reg_allocProg_env_7 init_env)
    [(«list_remap»,«v13»,
      Fun «v12»
        (Mat (Var (Short «v13»))
           [(Pcon (SOME (Short «[]»)) [],
             Mat (Var (Short «v12»))
               [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con NONE [Var (Short «v4»); Con NONE [Var (Short «v2»); Var (Short «v1»)]])])]);
            (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
             Mat (Var (Short «v12»))
               [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                 Mat (Var (Short «v8»))
                   [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                     Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v11»)]; Var (Short «v9»)])
                       [(Pcon (SOME (Short «None»)) [],
                         App Opapp
                           [App Opapp [Var (Short «list_remap»); Var (Short «v10»)];
                            Con NONE
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v11»)]; Var (Short «v6»)];
                                  Var (Short «v9»)];
                               Con NONE
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v6»)]; Var (Short «v11»)];
                                     Var (Short «v7»)]; App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]]]]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v5»],
                         App Opapp
                           [App Opapp [Var (Short «list_remap»); Var (Short «v10»)];
                            Con NONE [Var (Short «v9»); Con NONE [Var (Short «v7»); Var (Short «v6»)]]])])])])]))]
    «list_remap» -/
def list_remap_v : v :=
  Recclosure (merge_env reg_allocProg_env_7 init_env)
    [(implode (lit "list_remap"), implode (lit "v13"),
        Fun (implode (lit "v12"))
          (Mat (Ident («namespace».Short (implode (lit "v13"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con none
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Con none
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]])])]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                      Mat (Ident («namespace».Short (implode (lit "v8"))))
                        [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                            Mat
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v9")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "list_remap"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Con none
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                  Ident («namespace».Short (implode (lit "v6")))],
                                              Ident («namespace».Short (implode (lit "v9")))],
                                          Con none
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                          Ident («namespace».Short (implode (lit "v6")))],
                                                      Ident («namespace».Short (implode (lit "v11")))],
                                                  Ident («namespace».Short (implode (lit "v7")))],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v6"))),
                                                  Lit (IntLit (int_of_num 1))]]]]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v5"))],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "list_remap"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          Con none
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Ident («namespace».Short (implode (lit "v6")))]]])])])])]))]
    (implode (lit "list_remap"))

/- HOL4: reg_allocProg_env_8 = write «list_remap» list_remap_v reg_allocProg_env_7 -/
def reg_allocProg_env_8 : sem_env v := write (implode (lit "list_remap")) list_remap_v reg_allocProg_env_7

/- HOL4: mk_bij_aux_v =
  Recclosure (merge_env reg_allocProg_env_8 init_env)
    [(«mk_bij_aux»,«v11»,
      Fun «v12»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Short «Delta»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «list_remap»); Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «list_remap»); Var (Short «v1»)]; Var (Short «v12»)]]);
            (Pcon (SOME (Short «Set»)) [Pvar «v3»],
             App Opapp
               [App Opapp
                  [Var (Short «list_remap»);
                   App Opapp
                     [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                      App Opapp [Var (Short «toalist»); Var (Short «v3»)]]]; Var (Short «v12»)]);
            (Pcon (SOME (Short «Branch»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp
                  [App Opapp [Var (Short «mk_bij_aux»); Var (Short «v6»)];
                   App Opapp [App Opapp [Var (Short «mk_bij_aux»); Var (Short «v7»)]; Var (Short «v12»)]])
               (Mat (Var (Short «v8»))
                  [(Pcon (SOME (Short «None»)) [],Var (Short «v5»));
                   (Pcon (SOME (Short «Some»)) [Pvar «v4»],
                    App Opapp
                      [App Opapp
                         [Var (Short «list_remap»);
                          App Opapp
                            [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                             App Opapp [Var (Short «toalist»); Var (Short «v4»)]]]; Var (Short «v5»)])]));
            (Pcon (SOME (Short «Seq»)) [Pvar «v10»; Pvar «v9»],
             App Opapp
               [App Opapp [Var (Short «mk_bij_aux»); Var (Short «v10»)];
                App Opapp [App Opapp [Var (Short «mk_bij_aux»); Var (Short «v9»)]; Var (Short «v12»)]])]))] «mk_bij_aux» -/
def mk_bij_aux_v : v :=
  Recclosure (merge_env reg_allocProg_env_8 init_env)
    [(implode (lit "mk_bij_aux"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Short (implode (lit "Delta"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_remap"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "list_remap"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v12")))]]),
              (Pcon (some («namespace».Short (implode (lit "Set")))) [Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_remap"))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                Ident («namespace».Short (implode (lit "fst")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "toalist"))),
                                Ident («namespace».Short (implode (lit "v3")))]]],
                    Ident («namespace».Short (implode (lit "v12")))]),
              (Pcon (some («namespace».Short (implode (lit "Branch"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "mk_bij_aux"))),
                          Ident («namespace».Short (implode (lit "v6")))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "mk_bij_aux"))),
                              Ident («namespace».Short (implode (lit "v7")))],
                          Ident («namespace».Short (implode (lit "v12")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v8"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Ident («namespace».Short (implode (lit "v5")))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v4"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "list_remap"))),
                                App Opapp
                                  [App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "map")))),
                                        Ident («namespace».Short (implode (lit "fst")))],
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "toalist"))),
                                        Ident («namespace».Short (implode (lit "v4")))]]],
                            Ident («namespace».Short (implode (lit "v5")))])])),
              (Pcon (some («namespace».Short (implode (lit "Seq"))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "mk_bij_aux"))),
                        Ident («namespace».Short (implode (lit "v10")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "mk_bij_aux"))),
                            Ident («namespace».Short (implode (lit "v9")))],
                        Ident («namespace».Short (implode (lit "v12")))]])]))]
    (implode (lit "mk_bij_aux"))

/- HOL4: reg_allocProg_env_9 = write «mk_bij_aux» mk_bij_aux_v reg_allocProg_env_8 -/
def reg_allocProg_env_9 : sem_env v := write (implode (lit "mk_bij_aux")) mk_bij_aux_v reg_allocProg_env_8

/- HOL4: mk_bij_v =
  Closure (merge_env reg_allocProg_env_9 init_env) «v6»
    (Let (SOME «v5»)
       (App Opapp
          [App Opapp [Var (Short «mk_bij_aux»); Var (Short «v6»)];
           Con NONE [Con (SOME (Short «Ln»)) []; Con NONE [Con (SOME (Short «Ln»)) []; Lit (IntLit 0)]]])
       (Mat (Var (Short «v5»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con NONE [Var (Short «v4»); Con NONE [Var (Short «v2»); Var (Short «v1»)]])])])) -/
def mk_bij_v : v :=
  Closure (merge_env reg_allocProg_env_9 init_env) (implode (lit "v6"))
    (Let (some (implode (lit "v5")))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "mk_bij_aux"))), Ident («namespace».Short (implode (lit "v6")))],
          Con none
            [Con (some («namespace».Short (implode (lit "Ln")))) [],
              Con none [Con (some («namespace».Short (implode (lit "Ln")))) [], Lit (IntLit (int_of_num 0))]]])
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Con none
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Ident («namespace».Short (implode (lit "v1")))]])])]))

/- HOL4: reg_allocProg_env_10 = write «mk_bij» mk_bij_v reg_allocProg_env_9 -/
def reg_allocProg_env_10 : sem_env v := write (implode (lit "mk_bij")) mk_bij_v reg_allocProg_env_9

/- HOL4: is_phy_var_v =
  Closure (merge_env reg_allocProg_env_10 init_env) «v1»
    (App (Test Equal IntT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]; Lit (IntLit 0)]) -/
def is_phy_var_v : v :=
  Closure (merge_env reg_allocProg_env_10 init_env) (implode (lit "v1"))
    (App (Test ast.Equal IntT)
      [App (Arith (ast.Mod RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))],
        Lit (IntLit (int_of_num 0))])

/- HOL4: reg_allocProg_env_11 = write «is_phy_var» is_phy_var_v reg_allocProg_env_10 -/
def reg_allocProg_env_11 : sem_env v := write (implode (lit "is_phy_var")) is_phy_var_v reg_allocProg_env_10

/- HOL4: sp_default_v =
  Closure (merge_env reg_allocProg_env_11 init_env) «v3»
    (Fun «v2»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],
            If (App Opapp [Var (Short «is_phy_var»); Var (Short «v2»)])
              (App (Arith (Div RoundDown) IntT) [Var (Short «v2»); Lit (IntLit 2)]) (Lit (IntLit 0)));
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def sp_default_v : v :=
  Closure (merge_env reg_allocProg_env_11 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            If
              (App Opapp
                [Ident («namespace».Short (implode (lit "is_phy_var"))),
                  Ident («namespace».Short (implode (lit "v2")))])
              (App (Arith (ast.Div RoundDown) IntT)
                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
              (Lit (IntLit (int_of_num 0)))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: reg_allocProg_env_12 = write «sp_default» sp_default_v reg_allocProg_env_11 -/
def reg_allocProg_env_12 : sem_env v := write (implode (lit "sp_default")) sp_default_v reg_allocProg_env_11

/- HOL4: extract_tag_v =
  Closure (merge_env reg_allocProg_env_12 init_env) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «Fixed»)) [Pvar «v1»],Var (Short «v1»)); (Pcon (SOME (Short «Atemp»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Stemp»)) [],Lit (IntLit 0))]) -/
def extract_tag_v : v :=
  Closure (merge_env reg_allocProg_env_12 init_env) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Fixed")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Atemp")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Stemp")))) [], Lit (IntLit (int_of_num 0)))])

/- HOL4: reg_allocProg_env_13 = write «extract_tag» extract_tag_v reg_allocProg_env_12 -/
def reg_allocProg_env_13 : sem_env v := write (implode (lit "extract_tag")) extract_tag_v reg_allocProg_env_12

/- HOL4: sort_moves_v =
  Closure (merge_env reg_allocProg_env_13 init_env) «v7»
    (App Opapp
       [App Opapp
          [Var (Long «List» (Short «sort»));
           Fun «v6»
             (Mat (Var (Short «v6»))
                [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                  Fun «v3»
                    (Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         App (Test (Compare Gt) IntT) [Var (Short «v5»); Var (Short «v2»)])]))])]; Var (Short «v7»)]) -/
def sort_moves_v : v :=
  Closure (merge_env reg_allocProg_env_13 init_env) (implode (lit "v7"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "sort")))),
            Fun (implode (lit "v6"))
              (Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Fun (implode (lit "v3"))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App (Test (Compare Gt) IntT)
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v2")))])]))])],
        Ident («namespace».Short (implode (lit "v7")))])

/- HOL4: reg_allocProg_env_14 = write «sort_moves» sort_moves_v reg_allocProg_env_13 -/
def reg_allocProg_env_14 : sem_env v := write (implode (lit "sort_moves")) sort_moves_v reg_allocProg_env_13

/- HOL4: smerge_v =
  Recclosure (merge_env reg_allocProg_env_14 init_env)
    [(«smerge»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v10»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v9»));
            (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
             Mat (Var (Short «v9»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Var (Short «v8»); Var (Short «v7»)]);
                (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                 Mat (Var (Short «v6»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v8»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         If (App (Test (Compare Geq) IntT) [Var (Short «v2»); Var (Short «v4»)])
                           (Con (SOME (Short «::»))
                              [Con NONE [Var (Short «v2»); Var (Short «v1»)];
                               App Opapp
                                 [App Opapp [Var (Short «smerge»); Var (Short «v7»)];
                                  Con (SOME (Short «::»))
                                    [Con NONE [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v5»)]]])
                           (Con (SOME (Short «::»))
                              [Con NONE [Var (Short «v4»); Var (Short «v3»)];
                               App Opapp
                                 [App Opapp
                                    [Var (Short «smerge»);
                                     Con (SOME (Short «::»))
                                       [Con NONE [Var (Short «v2»); Var (Short «v1»)]; Var (Short «v7»)]];
                                  Var (Short «v5»)]]))])])])]))] «smerge» -/
def smerge_v : v :=
  Recclosure (merge_env reg_allocProg_env_14 init_env)
    [(implode (lit "smerge"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v9")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v9"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v8"))),
                          Ident («namespace».Short (implode (lit "v7")))]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                      Mat (Ident («namespace».Short (implode (lit "v6"))))
                        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                            Mat (Ident («namespace».Short (implode (lit "v8"))))
                              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                  If
                                    (App (Test (Compare Geq) IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        Ident («namespace».Short (implode (lit "v4")))])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "smerge"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con none
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    Ident («namespace».Short (implode (lit "v3")))],
                                                Ident («namespace».Short (implode (lit "v5")))]]])
                                    (Con (some («namespace».Short (implode (lit "::"))))
                                      [Con none
                                          [Ident («namespace».Short (implode (lit "v4"))),
                                            Ident («namespace».Short (implode (lit "v3")))],
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "smerge"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con none
                                                      [Ident («namespace».Short (implode (lit "v2"))),
                                                        Ident («namespace».Short (implode (lit "v1")))],
                                                    Ident («namespace».Short (implode (lit "v7")))]],
                                            Ident («namespace».Short (implode (lit "v5")))]]))])])])]))]
    (implode (lit "smerge"))

/- HOL4: reg_allocProg_env_15 = write «smerge» smerge_v reg_allocProg_env_14 -/
def reg_allocProg_env_15 : sem_env v := write (implode (lit "smerge")) smerge_v reg_allocProg_env_14

/- HOL4: sorted_mem_v =
  Recclosure (merge_env reg_allocProg_env_15 init_env)
    [(«sorted_mem»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v4»); Var (Short «v2»)])
               (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
               (If (App (Test (Compare Gt) IntT) [Var (Short «v4»); Var (Short «v2»)])
                  (App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
                  (App Opapp [App Opapp [Var (Short «sorted_mem»); Var (Short «v4»)]; Var (Short «v1»)])))]))]
    «sorted_mem» -/
def sorted_mem_v : v :=
  Recclosure (merge_env reg_allocProg_env_15 init_env)
    [(implode (lit "sorted_mem"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))])
                  (App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                  (If
                    (App (Test (Compare Gt) IntT)
                      [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))])
                    (App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sorted_mem"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v1")))])))]))]
    (implode (lit "sorted_mem"))

/- HOL4: reg_allocProg_env_16 = write «sorted_mem» sorted_mem_v reg_allocProg_env_15 -/
def reg_allocProg_env_16 : sem_env v := write (implode (lit "sorted_mem")) sorted_mem_v reg_allocProg_env_15

/- HOL4: sorted_insert_v =
  Recclosure (merge_env reg_allocProg_env_16 init_env)
    [(«sorted_insert»,«v5»,
      Fun «v3»
        (Fun «v4»
           (Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «[]»)) [],
                App Opapp
                  [Var (Long «List» (Short «rev»)); Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v3»)]]);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v5»); Var (Short «v2»)])
                  (App ListAppend
                     [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)];
                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])
                  (If (App (Test (Compare Gt) IntT) [Var (Short «v5»); Var (Short «v2»)])
                     (App ListAppend
                        [App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)];
                         Con (SOME (Short «::»))
                           [Var (Short «v5»); Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])
                     (App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «sorted_insert»); Var (Short «v5»)];
                            Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)]]; Var (Short «v1»)])))])))]
    «sorted_insert» -/
def sorted_insert_v : v :=
  Recclosure (merge_env reg_allocProg_env_16 init_env)
    [(implode (lit "sorted_insert"), implode (lit "v5"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v4"))
            (Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v3")))]]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v2")))])
                    (App ListAppend
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))]])
                    (If
                      (App (Test (Compare Gt) IntT)
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      (App ListAppend
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))]]])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sorted_insert"))),
                                  Ident («namespace».Short (implode (lit "v5")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Ident («namespace».Short (implode (lit "v1")))])))])))]
    (implode (lit "sorted_insert"))

/- HOL4: reg_allocProg_env_17 = write «sorted_insert» sorted_insert_v reg_allocProg_env_16 -/
def reg_allocProg_env_17 : sem_env v :=
  write (implode (lit "sorted_insert")) sorted_insert_v reg_allocProg_env_16

/- HOL4: safe_div_v =
  Closure (merge_env reg_allocProg_env_17 init_env) «v2»
    (Fun «v1»
       (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Lit (IntLit 0))
          (App (Arith (Div RoundDown) IntT) [Var (Short «v2»); Var (Short «v1»)]))) -/
def safe_div_v : v :=
  Closure (merge_env reg_allocProg_env_17 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
        (Lit (IntLit (int_of_num 0)))
        (App (Arith (ast.Div RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])))

/- HOL4: reg_allocProg_env_18 = write «safe_div» safe_div_v reg_allocProg_env_17 -/
def reg_allocProg_env_18 : sem_env v := write (implode (lit "safe_div")) safe_div_v reg_allocProg_env_17

/- HOL4: tag_col_v =
  Closure (merge_env reg_allocProg_env_18 init_env) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «Fixed»)) [Pvar «v1»],Var (Short «v1»)); (Pcon (SOME (Short «Atemp»)) [],Lit (IntLit 0));
        (Pcon (SOME (Short «Stemp»)) [],Lit (IntLit 0))]) -/
def tag_col_v : v :=
  Closure (merge_env reg_allocProg_env_18 init_env) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Fixed")))) [Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Atemp")))) [], Lit (IntLit (int_of_num 0))),
        (Pcon (some («namespace».Short (implode (lit "Stemp")))) [], Lit (IntLit (int_of_num 0)))])

/- HOL4: reg_allocProg_env_19 = write «tag_col» tag_col_v reg_allocProg_env_18 -/
def reg_allocProg_env_19 : sem_env v := write (implode (lit "tag_col")) tag_col_v reg_allocProg_env_18

/- HOL4: unbound_colour_v =
  Recclosure (merge_env reg_allocProg_env_19 init_env)
    [(«unbound_colour»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test (Compare Lt) IntT) [Var (Short «v3»); Var (Short «v2»)]) (Var (Short «v3»))
               (If (App (Test Equal IntT) [Var (Short «v2»); Var (Short «v3»)])
                  (App Opapp
                     [App Opapp [Var (Short «unbound_colour»); App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                      Var (Short «v1»)])
                  (App Opapp [App Opapp [Var (Short «unbound_colour»); Var (Short «v3»)]; Var (Short «v1»)])))]))]
    «unbound_colour» -/
def unbound_colour_v : v :=
  Recclosure (merge_env reg_allocProg_env_19 init_env)
    [(implode (lit "unbound_colour"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                  (Ident («namespace».Short (implode (lit "v3"))))
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "unbound_colour"))),
                            App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))]],
                        Ident («namespace».Short (implode (lit "v1")))])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "unbound_colour"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))])))]))]
    (implode (lit "unbound_colour"))

/- HOL4: reg_allocProg_env_20 = write «unbound_colour» unbound_colour_v reg_allocProg_env_19 -/
def reg_allocProg_env_20 : sem_env v :=
  write (implode (lit "unbound_colour")) unbound_colour_v reg_allocProg_env_19

/- HOL4: pri_move_insert_v =
  Closure (merge_env reg_allocProg_env_20 init_env) «v3»
    (Fun «v4»
       (Fun «v5»
          (Fun «v2»
             (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v4»)]; Var (Short «v2»)])
                [(Pcon (SOME (Short «None»)) [],
                  App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)];
                        Con (SOME (Short «::»))
                          [Con NONE [Var (Short «v3»); Var (Short «v5»)]; Con (SOME (Short «[]»)) []]];
                     Var (Short «v2»)]);
                 (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                  App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v4»)];
                        Con (SOME (Short «::»)) [Con NONE [Var (Short «v3»); Var (Short «v5»)]; Var (Short «v1»)]];
                     Var (Short «v2»)])])))) -/
def pri_move_insert_v : v :=
  Closure (merge_env reg_allocProg_env_20 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v2"))
          (Mat
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                    Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v2")))])
            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Ident («namespace».Short (implode (lit "v3"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v1")))]],
                    Ident («namespace».Short (implode (lit "v2")))])]))))

/- HOL4: reg_allocProg_env_21 = write «pri_move_insert» pri_move_insert_v reg_allocProg_env_20 -/
def reg_allocProg_env_21 : sem_env v :=
  write (implode (lit "pri_move_insert")) pri_move_insert_v reg_allocProg_env_20

/- HOL4: undir_move_insert_v =
  Closure (merge_env reg_allocProg_env_21 init_env) «v2»
    (Fun «v3»
       (Fun «v4»
          (Fun «v1»
             (App Opapp
                [App Opapp
                   [App Opapp [App Opapp [Var (Short «pri_move_insert»); Var (Short «v2»)]; Var (Short «v3»)];
                    Var (Short «v4»)];
                 App Opapp
                   [App Opapp
                      [App Opapp [App Opapp [Var (Short «pri_move_insert»); Var (Short «v2»)]; Var (Short «v4»)];
                       Var (Short «v3»)]; Var (Short «v1»)]])))) -/
def undir_move_insert_v : v :=
  Closure (merge_env reg_allocProg_env_21 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v4"))
        (Fun (implode (lit "v1"))
          (App Opapp
            [App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "pri_move_insert"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v4")))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "pri_move_insert"))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          Ident («namespace».Short (implode (lit "v4")))],
                      Ident («namespace».Short (implode (lit "v3")))],
                  Ident («namespace».Short (implode (lit "v1")))]]))))

/- HOL4: reg_allocProg_env_22 = write «undir_move_insert» undir_move_insert_v reg_allocProg_env_21 -/
def reg_allocProg_env_22 : sem_env v :=
  write (implode (lit "undir_move_insert")) undir_move_insert_v reg_allocProg_env_21

/- HOL4: moves_to_sp_v =
  Recclosure (merge_env reg_allocProg_env_22 init_env)
    [(«moves_to_sp»,«v9»,
      Fun «v8»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v8»));
            (Pcon (SOME (Short «::»)) [Pvar «v7»; Pvar «v6»],
             Let (SOME «v5») (Var (Short «v7»))
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        App Opapp
                          [App Opapp [Var (Short «moves_to_sp»); Var (Short «v6»)];
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [App Opapp [Var (Short «undir_move_insert»); Var (Short «v4»)]; Var (Short «v2»)];
                                 Var (Short «v1»)]; Var (Short «v8»)]])])]))]))] «moves_to_sp» -/
def moves_to_sp_v : v :=
  Recclosure (merge_env reg_allocProg_env_22 init_env)
    [(implode (lit "moves_to_sp"), implode (lit "v9"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v8")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5"))) (Ident («namespace».Short (implode (lit "v7"))))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "moves_to_sp"))),
                                      Ident («namespace».Short (implode (lit "v6")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "undir_move_insert"))),
                                                  Ident («namespace».Short (implode (lit "v4")))],
                                              Ident («namespace».Short (implode (lit "v2")))],
                                          Ident («namespace».Short (implode (lit "v1")))],
                                      Ident («namespace».Short (implode (lit "v8")))]])])]))]))]
    (implode (lit "moves_to_sp"))

/- HOL4: reg_allocProg_env_23 = write «moves_to_sp» moves_to_sp_v reg_allocProg_env_22 -/
def reg_allocProg_env_23 : sem_env v := write (implode (lit "moves_to_sp")) moves_to_sp_v reg_allocProg_env_22

/- HOL4: resort_moves_v =
  Closure (merge_env reg_allocProg_env_23 init_env) «v2»
    (App Opapp
       [App Opapp
          [Var (Short «sptree_map»);
           Fun «v1»
             (App Opapp
                [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                 App Opapp [Var (Short «sort_moves»); Var (Short «v1»)]])]; Var (Short «v2»)]) -/
def resort_moves_v : v :=
  Closure (merge_env reg_allocProg_env_23 init_env) (implode (lit "v2"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "sptree_map"))),
            Fun (implode (lit "v1"))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Ident («namespace».Short (implode (lit "snd")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "sort_moves"))),
                      Ident («namespace».Short (implode (lit "v1")))]])],
        Ident («namespace».Short (implode (lit "v2")))])

/- HOL4: reg_allocProg_env_24 = write «resort_moves» resort_moves_v reg_allocProg_env_23 -/
def reg_allocProg_env_24 : sem_env v :=
  write (implode (lit "resort_moves")) resort_moves_v reg_allocProg_env_23

/- HOL4: update_move_v =
  Closure (merge_env reg_allocProg_env_24 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v8»))
          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v5»))
              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                Let (SOME «v2») (App Opapp [Var (Short «v7»); Var (Short «v4»)])
                  (Let (SOME «v1») (App Opapp [Var (Short «v7»); Var (Short «v3»)])
                     (If (App (Test (Compare Leq) IntT) [Var (Short «v2»); Var (Short «v1»)])
                        (Con NONE [Var (Short «v6»); Con NONE [Var (Short «v2»); Var (Short «v1»)]])
                        (Con NONE [Var (Short «v6»); Con NONE [Var (Short «v1»); Var (Short «v2»)]]))))])])) -/
def update_move_v : v :=
  Closure (merge_env reg_allocProg_env_24 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v8"))))
        [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Let (some (implode (lit "v2")))
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v4")))])
                    (Let (some (implode (lit "v1")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v7"))),
                          Ident («namespace».Short (implode (lit "v3")))])
                      (If
                        (App (Test (Compare Leq) IntT)
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v1")))])
                        (Con none
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))]])
                        (Con none
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Con none
                              [Ident («namespace».Short (implode (lit "v1"))),
                                Ident («namespace».Short (implode (lit "v2")))]]))))])]))

/- HOL4: ∀x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_ v.
    LINEAR_SCAN_BIJECTION_STATE_TYPE (bijection_state x_5_x1_1_ x_4_x1_2_ x_3_x1_3_ x_2_x1_4_ x_1_x1_5_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4 v1_5.
      v = Conv (SOME (TypeStamp «Recordtypebijection_state» 141 0)) [v1_1; v1_2; v1_3; v1_4; v1_5] ∧
      SPTREE_SPT_TYPE NUM x_5_x1_1_ v1_1 ∧ SPTREE_SPT_TYPE NUM x_4_x1_2_ v1_2 ∧ NUM x_3_x1_3_ v1_3 ∧
      NUM x_2_x1_4_ v1_4 ∧ NUM x_1_x1_5_ v1_5 -/
def LINEAR_SCAN_BIJECTION_STATE_TYPE : bijection_state → semanticPrimitives.v → Prop
  | { bij := x_5_x1_1_, invbij := x_4_x1_2_, nmax := x_3_x1_3_, nstack := x_2_x1_4_, nalloc := x_1_x1_5_ }, v =>
    ∃ v1_1 v1_2 v1_3 v1_4 v1_5,
      v = Conv (some (TypeStamp (implode (lit "Recordtypebijection_state")) 141 0)) [v1_1, v1_2, v1_3, v1_4, v1_5] ∧
        SPTREE_SPT_TYPE NUM x_5_x1_1_ v1_1 ∧
          SPTREE_SPT_TYPE NUM x_4_x1_2_ v1_2 ∧ NUM x_3_x1_3_ v1_3 ∧ NUM x_2_x1_4_ v1_4 ∧ NUM x_1_x1_5_ v1_5

/- HOL4: reg_allocProg_env_25 = write «update_move» update_move_v reg_allocProg_env_24 -/
def reg_allocProg_env_25 : sem_env v := write (implode (lit "update_move")) update_move_v reg_allocProg_env_24

/- HOL4: reg_allocProg_env_26 =
  write_cons «Recordtypeira_state» (12,TypeStamp «Recordtypeira_state» 138 0) reg_allocProg_env_25 -/
def reg_allocProg_env_26 : sem_env v :=
  write_cons (implode (lit "Recordtypeira_state")) (12, TypeStamp (implode (lit "Recordtypeira_state")) 138 0)
    reg_allocProg_env_25

/- HOL4: recordtypeira_stateseldefadj_ls_v =
  Closure (merge_env reg_allocProg_env_26 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v12»))]) -/
def recordtypeira_stateseldefadj_ls_v : v :=
  Closure (merge_env reg_allocProg_env_26 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v12"))))])

/- HOL4: reg_allocProg_env_27 =
  write «recordtypeira_stateseldefadj_ls» recordtypeira_stateseldefadj_ls_v reg_allocProg_env_26 -/
def reg_allocProg_env_27 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefadj_ls")) recordtypeira_stateseldefadj_ls_v reg_allocProg_env_26

/- HOL4: recordtypeira_stateseldefnode_tag_v =
  Closure (merge_env reg_allocProg_env_27 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v11»))]) -/
def recordtypeira_stateseldefnode_tag_v : v :=
  Closure (merge_env reg_allocProg_env_27 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v11"))))])

/- HOL4: reg_allocProg_env_28 =
  write «recordtypeira_stateseldefnode_tag» recordtypeira_stateseldefnode_tag_v reg_allocProg_env_27 -/
def reg_allocProg_env_28 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefnode_tag")) recordtypeira_stateseldefnode_tag_v reg_allocProg_env_27

/- HOL4: recordtypeira_stateseldefdegrees_v =
  Closure (merge_env reg_allocProg_env_28 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v10»))]) -/
def recordtypeira_stateseldefdegrees_v : v :=
  Closure (merge_env reg_allocProg_env_28 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v10"))))])

/- HOL4: reg_allocProg_env_29 =
  write «recordtypeira_stateseldefdegrees» recordtypeira_stateseldefdegrees_v reg_allocProg_env_28 -/
def reg_allocProg_env_29 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefdegrees")) recordtypeira_stateseldefdegrees_v reg_allocProg_env_28

/- HOL4: recordtypeira_stateseldefdim_v =
  Closure (merge_env reg_allocProg_env_29 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v9»))]) -/
def recordtypeira_stateseldefdim_v : v :=
  Closure (merge_env reg_allocProg_env_29 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v9"))))])

/- HOL4: reg_allocProg_env_30 = write «recordtypeira_stateseldefdim» recordtypeira_stateseldefdim_v reg_allocProg_env_29 -/
def reg_allocProg_env_30 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefdim")) recordtypeira_stateseldefdim_v reg_allocProg_env_29

/- HOL4: recordtypeira_stateseldefsimp_wl_v =
  Closure (merge_env reg_allocProg_env_30 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v8»))]) -/
def recordtypeira_stateseldefsimp_wl_v : v :=
  Closure (merge_env reg_allocProg_env_30 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v8"))))])

/- HOL4: reg_allocProg_env_31 =
  write «recordtypeira_stateseldefsimp_wl» recordtypeira_stateseldefsimp_wl_v reg_allocProg_env_30 -/
def reg_allocProg_env_31 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefsimp_wl")) recordtypeira_stateseldefsimp_wl_v reg_allocProg_env_30

/- HOL4: recordtypeira_stateseldefspill_wl_v =
  Closure (merge_env reg_allocProg_env_31 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v7»))]) -/
def recordtypeira_stateseldefspill_wl_v : v :=
  Closure (merge_env reg_allocProg_env_31 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: reg_allocProg_env_32 =
  write «recordtypeira_stateseldefspill_wl» recordtypeira_stateseldefspill_wl_v reg_allocProg_env_31 -/
def reg_allocProg_env_32 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefspill_wl")) recordtypeira_stateseldefspill_wl_v reg_allocProg_env_31

/- HOL4: recordtypeira_stateseldeffreeze_wl_v =
  Closure (merge_env reg_allocProg_env_32 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def recordtypeira_stateseldeffreeze_wl_v : v :=
  Closure (merge_env reg_allocProg_env_32 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: reg_allocProg_env_33 =
  write «recordtypeira_stateseldeffreeze_wl» recordtypeira_stateseldeffreeze_wl_v reg_allocProg_env_32 -/
def reg_allocProg_env_33 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldeffreeze_wl")) recordtypeira_stateseldeffreeze_wl_v reg_allocProg_env_32

/- HOL4: recordtypeira_stateseldefavail_moves_wl_v =
  Closure (merge_env reg_allocProg_env_33 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def recordtypeira_stateseldefavail_moves_wl_v : v :=
  Closure (merge_env reg_allocProg_env_33 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: reg_allocProg_env_34 =
  write «recordtypeira_stateseldefavail_moves_wl» recordtypeira_stateseldefavail_moves_wl_v reg_allocProg_env_33 -/
def reg_allocProg_env_34 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefavail_moves_wl")) recordtypeira_stateseldefavail_moves_wl_v
    reg_allocProg_env_33

/- HOL4: recordtypeira_stateseldefunavail_moves_wl_v =
  Closure (merge_env reg_allocProg_env_34 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def recordtypeira_stateseldefunavail_moves_wl_v : v :=
  Closure (merge_env reg_allocProg_env_34 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: reg_allocProg_env_35 =
  write «recordtypeira_stateseldefunavail_moves_wl» recordtypeira_stateseldefunavail_moves_wl_v reg_allocProg_env_34 -/
def reg_allocProg_env_35 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefunavail_moves_wl")) recordtypeira_stateseldefunavail_moves_wl_v
    reg_allocProg_env_34

/- HOL4: recordtypeira_stateseldefcoalesced_v =
  Closure (merge_env reg_allocProg_env_35 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypeira_stateseldefcoalesced_v : v :=
  Closure (merge_env reg_allocProg_env_35 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: reg_allocProg_env_36 =
  write «recordtypeira_stateseldefcoalesced» recordtypeira_stateseldefcoalesced_v reg_allocProg_env_35 -/
def reg_allocProg_env_36 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefcoalesced")) recordtypeira_stateseldefcoalesced_v reg_allocProg_env_35

/- HOL4: recordtypeira_stateseldefmove_related_v =
  Closure (merge_env reg_allocProg_env_36 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypeira_stateseldefmove_related_v : v :=
  Closure (merge_env reg_allocProg_env_36 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: reg_allocProg_env_37 =
  write «recordtypeira_stateseldefmove_related» recordtypeira_stateseldefmove_related_v reg_allocProg_env_36 -/
def reg_allocProg_env_37 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefmove_related")) recordtypeira_stateseldefmove_related_v
    reg_allocProg_env_36

/- HOL4: recordtypeira_stateseldefstack_v =
  Closure (merge_env reg_allocProg_env_37 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypeira_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypeira_stateseldefstack_v : v :=
  Closure (merge_env reg_allocProg_env_37 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: reg_allocProg_env_38 =
  write «recordtypeira_stateseldefstack» recordtypeira_stateseldefstack_v reg_allocProg_env_37 -/
def reg_allocProg_env_38 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefstack")) recordtypeira_stateseldefstack_v reg_allocProg_env_37

/- HOL4: recordtypeira_stateseldefadj_ls_fupd_v =
  Closure (merge_env reg_allocProg_env_38 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [App Opapp [Var (Short «v13»); Var (Short «v12»)]; Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefadj_ls_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_38 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12")))],
                Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_39 =
  write «recordtypeira_stateseldefadj_ls_fupd» recordtypeira_stateseldefadj_ls_fupd_v reg_allocProg_env_38 -/
def reg_allocProg_env_39 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefadj_ls_fupd")) recordtypeira_stateseldefadj_ls_fupd_v
    reg_allocProg_env_38

/- HOL4: recordtypeira_stateseldefnode_tag_fupd_v =
  Closure (merge_env reg_allocProg_env_39 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); App Opapp [Var (Short «v13»); Var (Short «v11»)]; Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefnode_tag_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_39 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v11")))],
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_40 =
  write «recordtypeira_stateseldefnode_tag_fupd» recordtypeira_stateseldefnode_tag_fupd_v reg_allocProg_env_39 -/
def reg_allocProg_env_40 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefnode_tag_fupd")) recordtypeira_stateseldefnode_tag_fupd_v
    reg_allocProg_env_39

/- HOL4: recordtypeira_stateseldefdegrees_fupd_v =
  Closure (merge_env reg_allocProg_env_40 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); App Opapp [Var (Short «v13»); Var (Short «v10»)]; Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefdegrees_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_40 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_41 =
  write «recordtypeira_stateseldefdegrees_fupd» recordtypeira_stateseldefdegrees_fupd_v reg_allocProg_env_40 -/
def reg_allocProg_env_41 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefdegrees_fupd")) recordtypeira_stateseldefdegrees_fupd_v
    reg_allocProg_env_40

/- HOL4: recordtypeira_stateseldefdim_fupd_v =
  Closure (merge_env reg_allocProg_env_41 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); App Opapp [Var (Short «v13»); Var (Short «v9»)];
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefdim_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_41 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_42 =
  write «recordtypeira_stateseldefdim_fupd» recordtypeira_stateseldefdim_fupd_v reg_allocProg_env_41 -/
def reg_allocProg_env_42 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefdim_fupd")) recordtypeira_stateseldefdim_fupd_v reg_allocProg_env_41

/- HOL4: recordtypeira_stateseldefsimp_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_42 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               App Opapp [Var (Short «v13»); Var (Short «v8»)]; Var (Short «v7»); Var (Short «v6»); Var (Short «v5»);
               Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefsimp_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_42 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_43 =
  write «recordtypeira_stateseldefsimp_wl_fupd» recordtypeira_stateseldefsimp_wl_fupd_v reg_allocProg_env_42 -/
def reg_allocProg_env_43 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefsimp_wl_fupd")) recordtypeira_stateseldefsimp_wl_fupd_v
    reg_allocProg_env_42

/- HOL4: recordtypeira_stateseldefspill_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_43 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               App Opapp [Var (Short «v13»); Var (Short «v7»)]; Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefspill_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_43 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_44 =
  write «recordtypeira_stateseldefspill_wl_fupd» recordtypeira_stateseldefspill_wl_fupd_v reg_allocProg_env_43 -/
def reg_allocProg_env_44 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefspill_wl_fupd")) recordtypeira_stateseldefspill_wl_fupd_v
    reg_allocProg_env_43

/- HOL4: recordtypeira_stateseldeffreeze_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_44 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); App Opapp [Var (Short «v13»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldeffreeze_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_44 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_45 =
  write «recordtypeira_stateseldeffreeze_wl_fupd» recordtypeira_stateseldeffreeze_wl_fupd_v reg_allocProg_env_44 -/
def reg_allocProg_env_45 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldeffreeze_wl_fupd")) recordtypeira_stateseldeffreeze_wl_fupd_v
    reg_allocProg_env_44

/- HOL4: recordtypeira_stateseldefavail_moves_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_45 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); App Opapp [Var (Short «v13»); Var (Short «v5»)]; Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefavail_moves_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_45 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_46 =
  write «recordtypeira_stateseldefavail_moves_wl_fupd» recordtypeira_stateseldefavail_moves_wl_fupd_v
    reg_allocProg_env_45 -/
def reg_allocProg_env_46 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefavail_moves_wl_fupd")) recordtypeira_stateseldefavail_moves_wl_fupd_v
    reg_allocProg_env_45

/- HOL4: recordtypeira_stateseldefunavail_moves_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_46 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v13»); Var (Short «v4»)];
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefunavail_moves_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_46 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_47 =
  write «recordtypeira_stateseldefunavail_moves_wl_fupd» recordtypeira_stateseldefunavail_moves_wl_fupd_v
    reg_allocProg_env_46 -/
def reg_allocProg_env_47 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefunavail_moves_wl_fupd"))
    recordtypeira_stateseldefunavail_moves_wl_fupd_v reg_allocProg_env_46

/- HOL4: recordtypeira_stateseldefcoalesced_fupd_v =
  Closure (merge_env reg_allocProg_env_47 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               App Opapp [Var (Short «v13»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypeira_stateseldefcoalesced_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_47 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_48 =
  write «recordtypeira_stateseldefcoalesced_fupd» recordtypeira_stateseldefcoalesced_fupd_v reg_allocProg_env_47 -/
def reg_allocProg_env_48 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefcoalesced_fupd")) recordtypeira_stateseldefcoalesced_fupd_v
    reg_allocProg_env_47

/- HOL4: recordtypeira_stateseldefmove_related_fupd_v =
  Closure (merge_env reg_allocProg_env_48 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v13»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypeira_stateseldefmove_related_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_48 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_49 =
  write «recordtypeira_stateseldefmove_related_fupd» recordtypeira_stateseldefmove_related_fupd_v
    reg_allocProg_env_48 -/
def reg_allocProg_env_49 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefmove_related_fupd")) recordtypeira_stateseldefmove_related_fupd_v
    reg_allocProg_env_48

/- HOL4: recordtypeira_stateseldefstack_fupd_v =
  Closure (merge_env reg_allocProg_env_49 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypeira_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeira_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); App Opapp [Var (Short «v13»); Var (Short «v1»)]])])) -/
def recordtypeira_stateseldefstack_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_49 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeira_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: reg_allocProg_env_50 =
  write «recordtypeira_stateseldefstack_fupd» recordtypeira_stateseldefstack_fupd_v reg_allocProg_env_49 -/
def reg_allocProg_env_50 : sem_env v :=
  write (implode (lit "recordtypeira_stateseldefstack_fupd")) recordtypeira_stateseldefstack_fupd_v reg_allocProg_env_49

/- HOL4: reg_allocProg_env_51 =
  write_cons «Recordtypera_state» (12,TypeStamp «Recordtypera_state» 139 0) reg_allocProg_env_50 -/
def reg_allocProg_env_51 : sem_env v :=
  write_cons (implode (lit "Recordtypera_state")) (12, TypeStamp (implode (lit "Recordtypera_state")) 139 0)
    reg_allocProg_env_50

/- HOL4: recordtypera_stateseldefadj_ls_v =
  Closure (merge_env reg_allocProg_env_51 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v12»))]) -/
def recordtypera_stateseldefadj_ls_v : v :=
  Closure (merge_env reg_allocProg_env_51 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v12"))))])

/- HOL4: reg_allocProg_env_52 =
  write «recordtypera_stateseldefadj_ls» recordtypera_stateseldefadj_ls_v reg_allocProg_env_51 -/
def reg_allocProg_env_52 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefadj_ls")) recordtypera_stateseldefadj_ls_v reg_allocProg_env_51

/- HOL4: recordtypera_stateseldefnode_tag_v =
  Closure (merge_env reg_allocProg_env_52 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v11»))]) -/
def recordtypera_stateseldefnode_tag_v : v :=
  Closure (merge_env reg_allocProg_env_52 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v11"))))])

/- HOL4: reg_allocProg_env_53 =
  write «recordtypera_stateseldefnode_tag» recordtypera_stateseldefnode_tag_v reg_allocProg_env_52 -/
def reg_allocProg_env_53 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefnode_tag")) recordtypera_stateseldefnode_tag_v reg_allocProg_env_52

/- HOL4: recordtypera_stateseldefdegrees_v =
  Closure (merge_env reg_allocProg_env_53 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v10»))]) -/
def recordtypera_stateseldefdegrees_v : v :=
  Closure (merge_env reg_allocProg_env_53 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v10"))))])

/- HOL4: reg_allocProg_env_54 =
  write «recordtypera_stateseldefdegrees» recordtypera_stateseldefdegrees_v reg_allocProg_env_53 -/
def reg_allocProg_env_54 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefdegrees")) recordtypera_stateseldefdegrees_v reg_allocProg_env_53

/- HOL4: recordtypera_stateseldefdim_v =
  Closure (merge_env reg_allocProg_env_54 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v9»))]) -/
def recordtypera_stateseldefdim_v : v :=
  Closure (merge_env reg_allocProg_env_54 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v9"))))])

/- HOL4: reg_allocProg_env_55 = write «recordtypera_stateseldefdim» recordtypera_stateseldefdim_v reg_allocProg_env_54 -/
def reg_allocProg_env_55 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefdim")) recordtypera_stateseldefdim_v reg_allocProg_env_54

/- HOL4: recordtypera_stateseldefsimp_wl_v =
  Closure (merge_env reg_allocProg_env_55 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v8»))]) -/
def recordtypera_stateseldefsimp_wl_v : v :=
  Closure (merge_env reg_allocProg_env_55 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v8"))))])

/- HOL4: reg_allocProg_env_56 =
  write «recordtypera_stateseldefsimp_wl» recordtypera_stateseldefsimp_wl_v reg_allocProg_env_55 -/
def reg_allocProg_env_56 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefsimp_wl")) recordtypera_stateseldefsimp_wl_v reg_allocProg_env_55

/- HOL4: recordtypera_stateseldefspill_wl_v =
  Closure (merge_env reg_allocProg_env_56 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v7»))]) -/
def recordtypera_stateseldefspill_wl_v : v :=
  Closure (merge_env reg_allocProg_env_56 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v7"))))])

/- HOL4: reg_allocProg_env_57 =
  write «recordtypera_stateseldefspill_wl» recordtypera_stateseldefspill_wl_v reg_allocProg_env_56 -/
def reg_allocProg_env_57 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefspill_wl")) recordtypera_stateseldefspill_wl_v reg_allocProg_env_56

/- HOL4: recordtypera_stateseldeffreeze_wl_v =
  Closure (merge_env reg_allocProg_env_57 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v6»))]) -/
def recordtypera_stateseldeffreeze_wl_v : v :=
  Closure (merge_env reg_allocProg_env_57 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: reg_allocProg_env_58 =
  write «recordtypera_stateseldeffreeze_wl» recordtypera_stateseldeffreeze_wl_v reg_allocProg_env_57 -/
def reg_allocProg_env_58 : sem_env v :=
  write (implode (lit "recordtypera_stateseldeffreeze_wl")) recordtypera_stateseldeffreeze_wl_v reg_allocProg_env_57

/- HOL4: recordtypera_stateseldefavail_moves_wl_v =
  Closure (merge_env reg_allocProg_env_58 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v5»))]) -/
def recordtypera_stateseldefavail_moves_wl_v : v :=
  Closure (merge_env reg_allocProg_env_58 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v5"))))])

/- HOL4: reg_allocProg_env_59 =
  write «recordtypera_stateseldefavail_moves_wl» recordtypera_stateseldefavail_moves_wl_v reg_allocProg_env_58 -/
def reg_allocProg_env_59 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefavail_moves_wl")) recordtypera_stateseldefavail_moves_wl_v
    reg_allocProg_env_58

/- HOL4: recordtypera_stateseldefunavail_moves_wl_v =
  Closure (merge_env reg_allocProg_env_59 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v4»))]) -/
def recordtypera_stateseldefunavail_moves_wl_v : v :=
  Closure (merge_env reg_allocProg_env_59 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: reg_allocProg_env_60 =
  write «recordtypera_stateseldefunavail_moves_wl» recordtypera_stateseldefunavail_moves_wl_v reg_allocProg_env_59 -/
def reg_allocProg_env_60 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefunavail_moves_wl")) recordtypera_stateseldefunavail_moves_wl_v
    reg_allocProg_env_59

/- HOL4: recordtypera_stateseldefcoalesced_v =
  Closure (merge_env reg_allocProg_env_60 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def recordtypera_stateseldefcoalesced_v : v :=
  Closure (merge_env reg_allocProg_env_60 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: reg_allocProg_env_61 =
  write «recordtypera_stateseldefcoalesced» recordtypera_stateseldefcoalesced_v reg_allocProg_env_60 -/
def reg_allocProg_env_61 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefcoalesced")) recordtypera_stateseldefcoalesced_v reg_allocProg_env_60

/- HOL4: recordtypera_stateseldefmove_related_v =
  Closure (merge_env reg_allocProg_env_61 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def recordtypera_stateseldefmove_related_v : v :=
  Closure (merge_env reg_allocProg_env_61 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: reg_allocProg_env_62 =
  write «recordtypera_stateseldefmove_related» recordtypera_stateseldefmove_related_v reg_allocProg_env_61 -/
def reg_allocProg_env_62 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefmove_related")) recordtypera_stateseldefmove_related_v
    reg_allocProg_env_61

/- HOL4: recordtypera_stateseldefstack_v =
  Closure (merge_env reg_allocProg_env_62 init_env) «v13»
    (Mat (Var (Short «v13»))
       [(Pcon (SOME (Short «Recordtypera_state»))
           [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
            Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def recordtypera_stateseldefstack_v : v :=
  Closure (merge_env reg_allocProg_env_62 init_env) (implode (lit "v13"))
    (Mat (Ident («namespace».Short (implode (lit "v13"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
              Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
              Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
              Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: reg_allocProg_env_63 =
  write «recordtypera_stateseldefstack» recordtypera_stateseldefstack_v reg_allocProg_env_62 -/
def reg_allocProg_env_63 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefstack")) recordtypera_stateseldefstack_v reg_allocProg_env_62

/- HOL4: recordtypera_stateseldefadj_ls_fupd_v =
  Closure (merge_env reg_allocProg_env_63 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [App Opapp [Var (Short «v13»); Var (Short «v12»)]; Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefadj_ls_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_63 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v12")))],
                Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_64 =
  write «recordtypera_stateseldefadj_ls_fupd» recordtypera_stateseldefadj_ls_fupd_v reg_allocProg_env_63 -/
def reg_allocProg_env_64 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefadj_ls_fupd")) recordtypera_stateseldefadj_ls_fupd_v reg_allocProg_env_63

/- HOL4: recordtypera_stateseldefnode_tag_fupd_v =
  Closure (merge_env reg_allocProg_env_64 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); App Opapp [Var (Short «v13»); Var (Short «v11»)]; Var (Short «v10»); Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefnode_tag_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_64 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v11")))],
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_65 =
  write «recordtypera_stateseldefnode_tag_fupd» recordtypera_stateseldefnode_tag_fupd_v reg_allocProg_env_64 -/
def reg_allocProg_env_65 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefnode_tag_fupd")) recordtypera_stateseldefnode_tag_fupd_v
    reg_allocProg_env_64

/- HOL4: recordtypera_stateseldefdegrees_fupd_v =
  Closure (merge_env reg_allocProg_env_65 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); App Opapp [Var (Short «v13»); Var (Short «v10»)]; Var (Short «v9»);
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefdegrees_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_65 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8"))),
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_66 =
  write «recordtypera_stateseldefdegrees_fupd» recordtypera_stateseldefdegrees_fupd_v reg_allocProg_env_65 -/
def reg_allocProg_env_66 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefdegrees_fupd")) recordtypera_stateseldefdegrees_fupd_v
    reg_allocProg_env_65

/- HOL4: recordtypera_stateseldefdim_fupd_v =
  Closure (merge_env reg_allocProg_env_66 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); App Opapp [Var (Short «v13»); Var (Short «v9»)];
               Var (Short «v8»); Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefdim_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_66 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v9")))],
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_67 =
  write «recordtypera_stateseldefdim_fupd» recordtypera_stateseldefdim_fupd_v reg_allocProg_env_66 -/
def reg_allocProg_env_67 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefdim_fupd")) recordtypera_stateseldefdim_fupd_v reg_allocProg_env_66

/- HOL4: recordtypera_stateseldefsimp_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_67 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»);
               App Opapp [Var (Short «v13»); Var (Short «v8»)]; Var (Short «v7»); Var (Short «v6»); Var (Short «v5»);
               Var (Short «v4»); Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefsimp_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_67 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6"))),
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_68 =
  write «recordtypera_stateseldefsimp_wl_fupd» recordtypera_stateseldefsimp_wl_fupd_v reg_allocProg_env_67 -/
def reg_allocProg_env_68 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefsimp_wl_fupd")) recordtypera_stateseldefsimp_wl_fupd_v
    reg_allocProg_env_67

/- HOL4: recordtypera_stateseldefspill_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_68 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               App Opapp [Var (Short «v13»); Var (Short «v7»)]; Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefspill_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_68 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_69 =
  write «recordtypera_stateseldefspill_wl_fupd» recordtypera_stateseldefspill_wl_fupd_v reg_allocProg_env_68 -/
def reg_allocProg_env_69 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefspill_wl_fupd")) recordtypera_stateseldefspill_wl_fupd_v
    reg_allocProg_env_68

/- HOL4: recordtypera_stateseldeffreeze_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_69 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); App Opapp [Var (Short «v13»); Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldeffreeze_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_69 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v6")))],
                Ident («namespace».Short (implode (lit "v5"))), Ident («namespace».Short (implode (lit "v4"))),
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_70 =
  write «recordtypera_stateseldeffreeze_wl_fupd» recordtypera_stateseldeffreeze_wl_fupd_v reg_allocProg_env_69 -/
def reg_allocProg_env_70 : sem_env v :=
  write (implode (lit "recordtypera_stateseldeffreeze_wl_fupd")) recordtypera_stateseldeffreeze_wl_fupd_v
    reg_allocProg_env_69

/- HOL4: recordtypera_stateseldefavail_moves_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_70 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); App Opapp [Var (Short «v13»); Var (Short «v5»)]; Var (Short «v4»);
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefavail_moves_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_70 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_71 =
  write «recordtypera_stateseldefavail_moves_wl_fupd» recordtypera_stateseldefavail_moves_wl_fupd_v
    reg_allocProg_env_70 -/
def reg_allocProg_env_71 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefavail_moves_wl_fupd")) recordtypera_stateseldefavail_moves_wl_fupd_v
    reg_allocProg_env_70

/- HOL4: recordtypera_stateseldefunavail_moves_wl_fupd_v =
  Closure (merge_env reg_allocProg_env_71 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); App Opapp [Var (Short «v13»); Var (Short «v4»)];
               Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefunavail_moves_wl_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_71 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v4")))],
                Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_72 =
  write «recordtypera_stateseldefunavail_moves_wl_fupd» recordtypera_stateseldefunavail_moves_wl_fupd_v
    reg_allocProg_env_71 -/
def reg_allocProg_env_72 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefunavail_moves_wl_fupd")) recordtypera_stateseldefunavail_moves_wl_fupd_v
    reg_allocProg_env_71

/- HOL4: recordtypera_stateseldefcoalesced_fupd_v =
  Closure (merge_env reg_allocProg_env_72 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»);
               App Opapp [Var (Short «v13»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def recordtypera_stateseldefcoalesced_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_72 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_73 =
  write «recordtypera_stateseldefcoalesced_fupd» recordtypera_stateseldefcoalesced_fupd_v reg_allocProg_env_72 -/
def reg_allocProg_env_73 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefcoalesced_fupd")) recordtypera_stateseldefcoalesced_fupd_v
    reg_allocProg_env_72

/- HOL4: recordtypera_stateseldefmove_related_fupd_v =
  Closure (merge_env reg_allocProg_env_73 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               App Opapp [Var (Short «v13»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def recordtypera_stateseldefmove_related_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_73 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: reg_allocProg_env_74 =
  write «recordtypera_stateseldefmove_related_fupd» recordtypera_stateseldefmove_related_fupd_v reg_allocProg_env_73 -/
def reg_allocProg_env_74 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefmove_related_fupd")) recordtypera_stateseldefmove_related_fupd_v
    reg_allocProg_env_73

/- HOL4: recordtypera_stateseldefstack_fupd_v =
  Closure (merge_env reg_allocProg_env_74 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v14»))
          [(Pcon (SOME (Short «Recordtypera_state»))
              [Pvar «v12»; Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»; Pvar «v7»; Pvar «v6»; Pvar «v5»; Pvar «v4»;
               Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypera_state»))
              [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»);
               Var (Short «v7»); Var (Short «v6»); Var (Short «v5»); Var (Short «v4»); Var (Short «v3»);
               Var (Short «v2»); App Opapp [Var (Short «v13»); Var (Short «v1»)]])])) -/
def recordtypera_stateseldefstack_fupd_v : v :=
  Closure (merge_env reg_allocProg_env_74 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v14"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10")),
                Pvar (implode (lit "v9")), Pvar (implode (lit "v8")), Pvar (implode (lit "v7")),
                Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4")),
                Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypera_state"))))
              [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7"))),
                Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3"))),
                Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: reg_allocProg_env_75 =
  write «recordtypera_stateseldefstack_fupd» recordtypera_stateseldefstack_fupd_v reg_allocProg_env_74 -/
def reg_allocProg_env_75 : sem_env v :=
  write (implode (lit "recordtypera_stateseldefstack_fupd")) recordtypera_stateseldefstack_fupd_v reg_allocProg_env_74

end reg_allocProg
