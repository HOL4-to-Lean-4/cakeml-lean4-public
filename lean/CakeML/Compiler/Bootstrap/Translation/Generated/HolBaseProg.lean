import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlint
import CakeML.Basis.Pure.Mlmap
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Repl.ReplInitEnvProg
import CakeML.Compiler.Repl.ReplModuleProg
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
import CakeML.Prelude.ErrorMonad
import CakeML.Prelude.FiniteMap
import CakeML.Prelude.Gcd
import CakeML.Prelude.Grammar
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
import CakeML.Prelude.Location
import CakeML.Prelude.LogicalOverloads
import CakeML.Prelude.M16Library
import CakeML.Prelude.M18Library
import CakeML.Prelude.Multiword
import CakeML.Prelude.Numerals
import CakeML.Prelude.ParserSizes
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
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.ReplInitEnvProg
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace hol_baseProg
open HOL
open MapProg (MAP_TYPE)
open ast (Andalso App Arith BoolT Compare Con Equality FromTo Fun Ident If IntLit IntT Leq Let Lit Log Lsl Lsr Lt Mat Opapp Orelse Pcon Pvar RoundDown Shift StrLit Test W64 W8 Word64 WordT arith div_round exp lop op opb pat prim_type shift test word_size)
open errorMonad (error)
open grammar (Lf NT Nd TOK parsetree symbol)
open location (EOFpt POSN UNKNOWNpt locn)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (eval_rel init_env merge_env write write_cons)
open ml_translator (INT LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE build_state no_change_refs)
open mlint (int_cmp)
open mlmap (empty map)
open mlstring (fast_compare implode mlstring)
open repl_init_envProg (repl_init_envProg_env)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Recclosure Refv TypeStamp W8array sem_env stamp state store_v v)
open std_prelude (SUM_TYPE)

/- HOL4: fempty_1 = empty num_cmp -/
def fempty_1 {β : Type} : map Nat β := empty num_compare

/- HOL4: fempty_0 = empty int_cmp -/
def fempty_0 {β : Type} : map Int β := empty int_cmp

/- HOL4: fempty = empty fast_compare -/
def fempty {β : Type} : map mlstring β := empty fast_compare

/- HOL4: list_el_v =
  Recclosure (merge_env repl_init_envProg_env init_env)
    [(«list_el»,«v2»,
      Fun «v1»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (App Opapp [Var (Long «List» (Short «hd»)); Var (Short «v1»)])
           (App Opapp
              [App Opapp
                 [Var (Short «list_el»);
                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»)))]; App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v1»)]])))] «list_el» -/
def list_el_v : v :=
  Recclosure (merge_env repl_init_envProg_env init_env)
    [(implode (lit "list_el"), implode (lit "v2"),
        Fun (implode (lit "v1"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "hd")))),
                Ident («namespace».Short (implode (lit "v1")))])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "list_el"))),
                    Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "tl")))),
                    Ident («namespace».Short (implode (lit "v1")))]])))]
    (implode (lit "list_el"))

/- HOL4: hol_baseProg_env = write «list_el» list_el_v repl_init_envProg_env -/
def hol_baseProg_env : sem_env v := write (implode (lit "list_el")) list_el_v repl_init_envProg_env

/- HOL4: list_rev_v =
  Recclosure (merge_env hol_baseProg_env init_env)
    [(«list_rev»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp [Var (Short «list_rev»); Var (Short «v1»)];
                Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v3»)]])]))] «list_rev» -/
def list_rev_v : v :=
  Recclosure (merge_env hol_baseProg_env init_env)
    [(implode (lit "list_rev"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_rev"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v3")))]])]))]
    (implode (lit "list_rev"))

/- HOL4: hol_baseProg_env_0 = write «list_rev» list_rev_v hol_baseProg_env -/
def hol_baseProg_env_0 : sem_env v := write (implode (lit "list_rev")) list_rev_v hol_baseProg_env

/- HOL4: list_take_v =
  Recclosure (merge_env hol_baseProg_env_0 init_env)
    [(«list_take»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
               (Con (SOME (Short «::»))
                  [Var (Short «v2»);
                   App Opapp
                     [App Opapp
                        [Var (Short «list_take»);
                         Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»)))]; Var (Short «v1»)]]))]))] «list_take» -/
def list_take_v : v :=
  Recclosure (merge_env hol_baseProg_env_0 init_env)
    [(implode (lit "list_take"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "[]")))) [])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "list_take"))),
                              Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                          Ident («namespace».Short (implode (lit "v1")))]]))]))]
    (implode (lit "list_take"))

/- HOL4: hol_baseProg_env_1 = write «list_take» list_take_v hol_baseProg_env_0 -/
def hol_baseProg_env_1 : sem_env v := write (implode (lit "list_take")) list_take_v hol_baseProg_env_0

/- HOL4: list_drop_v =
  Recclosure (merge_env hol_baseProg_env_1 init_env)
    [(«list_drop»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)])
               (App Opapp
                  [App Opapp
                     [Var (Short «list_drop»);
                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                           (Var (Short «k»)))]; Var (Short «v1»)]))]))] «list_drop» -/
def list_drop_v : v :=
  Recclosure (merge_env hol_baseProg_env_1 init_env)
    [(implode (lit "list_drop"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_drop"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "list_drop"))

/- HOL4: hol_baseProg_env_2 = write «list_drop» list_drop_v hol_baseProg_env_1 -/
def hol_baseProg_env_2 : sem_env v := write (implode (lit "list_drop")) list_drop_v hol_baseProg_env_1

/- HOL4: list_list_to_set_v =
  Recclosure (merge_env hol_baseProg_env_2 init_env)
    [(«list_list_to_set»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Log Orelse (App Equality [Var (Short «v4»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «list_list_to_set»); Var (Short «v1»)]; Var (Short «v4»)]))]))]
    «list_list_to_set» -/
def list_list_to_set_v : v :=
  Recclosure (merge_env hol_baseProg_env_2 init_env)
    [(implode (lit "list_list_to_set"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Log Orelse
                  (App Equality
                    [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_list_to_set"))),
                          Ident («namespace».Short (implode (lit "v1")))],
                      Ident («namespace».Short (implode (lit "v4")))]))]))]
    (implode (lit "list_list_to_set"))

/- HOL4: hol_baseProg_env_3 = write «list_list_to_set» list_list_to_set_v hol_baseProg_env_2 -/
def hol_baseProg_env_3 : sem_env v :=
  write (implode (lit "list_list_to_set")) list_list_to_set_v hol_baseProg_env_2

/- HOL4: rich_list_count_list_aux_v =
  Recclosure (merge_env hol_baseProg_env_3 init_env)
    [(«rich_list_count_list_aux»,«v2»,
      Fun «v1»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v1»))
           (App Opapp
              [App Opapp
                 [Var (Short «rich_list_count_list_aux»);
                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»)))];
               Con (SOME (Short «::»))
                 [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)])
                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                       (Var (Short «k»))); Var (Short «v1»)]])))] «rich_list_count_list_aux» -/
def rich_list_count_list_aux_v : v :=
  Recclosure (merge_env hol_baseProg_env_3 init_env)
    [(implode (lit "rich_list_count_list_aux"), implode (lit "v2"),
        Fun (implode (lit "v1"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Ident («namespace».Short (implode (lit "v1"))))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "rich_list_count_list_aux"))),
                    Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                    Ident («namespace».Short (implode (lit "v1")))]])))]
    (implode (lit "rich_list_count_list_aux"))

/- HOL4: hol_baseProg_env_4 = write «rich_list_count_list_aux» rich_list_count_list_aux_v hol_baseProg_env_3 -/
def hol_baseProg_env_4 : sem_env v :=
  write (implode (lit "rich_list_count_list_aux")) rich_list_count_list_aux_v hol_baseProg_env_3

/- HOL4: rich_list_count_list_v =
  Closure (merge_env hol_baseProg_env_4 init_env) «v1»
    (App Opapp [App Opapp [Var (Short «rich_list_count_list_aux»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def rich_list_count_list_v : v :=
  Closure (merge_env hol_baseProg_env_4 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "rich_list_count_list_aux"))),
            Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: hol_baseProg_env_5 = write «rich_list_count_list» rich_list_count_list_v hol_baseProg_env_4 -/
def hol_baseProg_env_5 : sem_env v :=
  write (implode (lit "rich_list_count_list")) rich_list_count_list_v hol_baseProg_env_4

/- HOL4: option_option_bind_v =
  Closure (merge_env hol_baseProg_env_5 init_env) «v3»
    (Fun «v2»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Opapp [Var (Short «v2»); Var (Short «v1»)])])) -/
def option_option_bind_v : v :=
  Closure (merge_env hol_baseProg_env_5 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: hol_baseProg_env_6 = write «option_option_bind» option_option_bind_v hol_baseProg_env_5 -/
def hol_baseProg_env_6 : sem_env v :=
  write (implode (lit "option_option_bind")) option_option_bind_v hol_baseProg_env_5

/- HOL4: option_option_bind_1_v =
  Closure (merge_env hol_baseProg_env_6 init_env) «v3»
    (Fun «v2»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Opapp [Var (Short «v2»); Var (Short «v1»)])])) -/
def option_option_bind_1_v : v :=
  Closure (merge_env hol_baseProg_env_6 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: hol_baseProg_env_7 = write «option_option_bind_1» option_option_bind_1_v hol_baseProg_env_6 -/
def hol_baseProg_env_7 : sem_env v :=
  write (implode (lit "option_option_bind_1")) option_option_bind_1_v hol_baseProg_env_6

/- HOL4: list_opt_mmap_v =
  Recclosure (merge_env hol_baseProg_env_7 init_env)
    [(«list_opt_mmap»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v6»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             App Opapp
               [App Opapp [Var (Short «option_option_bind»); App Opapp [Var (Short «v5»); Var (Short «v4»)]];
                Fun «v2»
                  (App Opapp
                     [App Opapp
                        [Var (Short «option_option_bind_1»);
                         App Opapp [App Opapp [Var (Short «list_opt_mmap»); Var (Short «v5»)]; Var (Short «v3»)]];
                      Fun «v1»
                        (Con (SOME (Short «Some»)) [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]])])])]))]
    «list_opt_mmap» -/
def list_opt_mmap_v : v :=
  Recclosure (merge_env hol_baseProg_env_7 init_env)
    [(implode (lit "list_opt_mmap"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Some"))))
                  [Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "option_option_bind"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "v5"))),
                            Ident («namespace».Short (implode (lit "v4")))]],
                    Fun (implode (lit "v2"))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "option_option_bind_1"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "list_opt_mmap"))),
                                      Ident («namespace».Short (implode (lit "v5")))],
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Fun (implode (lit "v1"))
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]])])])]))]
    (implode (lit "list_opt_mmap"))

/- HOL4: hol_baseProg_env_8 = write «list_opt_mmap» list_opt_mmap_v hol_baseProg_env_7 -/
def hol_baseProg_env_8 : sem_env v := write (implode (lit "list_opt_mmap")) list_opt_mmap_v hol_baseProg_env_7

/- HOL4: list_dropwhile_v =
  Recclosure (merge_env hol_baseProg_env_8 init_env)
    [(«list_dropwhile»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
               (App Opapp [App Opapp [Var (Short «list_dropwhile»); Var (Short «v3»)]; Var (Short «v1»)])
               (Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]))]))] «list_dropwhile» -/
def list_dropwhile_v : v :=
  Recclosure (merge_env hol_baseProg_env_8 init_env)
    [(implode (lit "list_dropwhile"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "list_dropwhile"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "list_dropwhile"))

/- HOL4: hol_baseProg_env_9 = write «list_dropwhile» list_dropwhile_v hol_baseProg_env_8 -/
def hol_baseProg_env_9 : sem_env v :=
  write (implode (lit "list_dropwhile")) list_dropwhile_v hol_baseProg_env_8

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def fempty_v : v := (HOL.Aux.specPick fun x => MAP_TYPE STRING_TYPE UNIT_TYPE fempty x ∧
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
          (merge_env hol_baseProg_env_9 init_env)
          (Con (some («namespace».Short (implode (lit "Map"))))
            [Ident
                («namespace».Long (implode (lit "String"))
                  («namespace».Long (implode (lit "Fast")) («namespace».Short (implode (lit "compare"))))),
              Con (some («namespace».Short (implode (lit "Tip")))) []])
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
            (Con (some («namespace».Short (implode (lit "Map"))))
              [Ident
                  («namespace».Long (implode (lit "String"))
                    («namespace».Long (implode (lit "Fast")) («namespace».Short (implode (lit "compare"))))),
                Con (some («namespace».Short (implode (lit "Tip")))) []]) →
          refs' = [])).val

/- HOL4: hol_baseProg_env_10 = write «fempty» fempty_v hol_baseProg_env_9 -/
def hol_baseProg_env_10 : sem_env v := write (implode (lit "fempty")) fempty_v hol_baseProg_env_9

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def fempty_0_v : v := (HOL.Aux.specPick fun x => MAP_TYPE INT UNIT_TYPE fempty_0 x ∧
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
          (merge_env hol_baseProg_env_10 init_env)
          (Con (some («namespace».Short (implode (lit "Map"))))
            [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "compare")))),
              Con (some («namespace».Short (implode (lit "Tip")))) []])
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
            (Con (some («namespace».Short (implode (lit "Map"))))
              [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "compare")))),
                Con (some («namespace».Short (implode (lit "Tip")))) []]) →
          refs' = [])).val

/- HOL4: hol_baseProg_env_11 = write «fempty_0» fempty_0_v hol_baseProg_env_10 -/
def hol_baseProg_env_11 : sem_env v := write (implode (lit "fempty_0")) fempty_0_v hol_baseProg_env_10

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def fempty_1_v : v := (HOL.Aux.specPick fun x => MAP_TYPE NUM UNIT_TYPE fempty_1 x ∧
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
          (merge_env hol_baseProg_env_11 init_env)
          (Con (some («namespace».Short (implode (lit "Map"))))
            [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "compare")))),
              Con (some («namespace».Short (implode (lit "Tip")))) []])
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
            (Con (some («namespace».Short (implode (lit "Map"))))
              [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "compare")))),
                Con (some («namespace».Short (implode (lit "Tip")))) []]) →
          refs' = [])).val

/- HOL4: hol_baseProg_env_12 = write «fempty_1» fempty_1_v hol_baseProg_env_11 -/
def hol_baseProg_env_12 : sem_env v := write (implode (lit "fempty_1")) fempty_1_v hol_baseProg_env_11

/- HOL4: alist_to_fmap_v =
  Closure (merge_env hol_baseProg_env_12 init_env) «v5»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Long «List» (Short «foldr»));
              Fun «v4»
                (Mat (Var (Short «v4»))
                   [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                     Fun «v1»
                       (App Opapp
                          [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v1»)]; Var (Short «v3»)];
                           Var (Short «v2»)]))])]; Var (Short «fempty»)]; Var (Short «v5»)]) -/
def alist_to_fmap_v : v :=
  Closure (merge_env hol_baseProg_env_12 init_env) (implode (lit "v5"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                Fun (implode (lit "v4"))
                  (Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Fun (implode (lit "v1"))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "Map"))
                                          («namespace».Short (implode (lit "insert")))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v2")))]))])],
            Ident («namespace».Short (implode (lit "fempty")))],
        Ident («namespace».Short (implode (lit "v5")))])

/- HOL4: hol_baseProg_env_13 = write «alist_to_fmap» alist_to_fmap_v hol_baseProg_env_12 -/
def hol_baseProg_env_13 : sem_env v :=
  write (implode (lit "alist_to_fmap")) alist_to_fmap_v hol_baseProg_env_12

/- HOL4: alist_to_fmap_1_v =
  Closure (merge_env hol_baseProg_env_13 init_env) «v5»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Long «List» (Short «foldr»));
              Fun «v4»
                (Mat (Var (Short «v4»))
                   [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                     Fun «v1»
                       (App Opapp
                          [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v1»)]; Var (Short «v3»)];
                           Var (Short «v2»)]))])]; Var (Short «fempty_0»)]; Var (Short «v5»)]) -/
def alist_to_fmap_1_v : v :=
  Closure (merge_env hol_baseProg_env_13 init_env) (implode (lit "v5"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                Fun (implode (lit "v4"))
                  (Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Fun (implode (lit "v1"))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "Map"))
                                          («namespace».Short (implode (lit "insert")))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v2")))]))])],
            Ident («namespace».Short (implode (lit "fempty_0")))],
        Ident («namespace».Short (implode (lit "v5")))])

/- HOL4: hol_baseProg_env_14 = write «alist_to_fmap_1» alist_to_fmap_1_v hol_baseProg_env_13 -/
def hol_baseProg_env_14 : sem_env v :=
  write (implode (lit "alist_to_fmap_1")) alist_to_fmap_1_v hol_baseProg_env_13

/- HOL4: alist_to_fmap_2_v =
  Closure (merge_env hol_baseProg_env_14 init_env) «v5»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Long «List» (Short «foldr»));
              Fun «v4»
                (Mat (Var (Short «v4»))
                   [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                     Fun «v1»
                       (App Opapp
                          [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v1»)]; Var (Short «v3»)];
                           Var (Short «v2»)]))])]; Var (Short «fempty_1»)]; Var (Short «v5»)]) -/
def alist_to_fmap_2_v : v :=
  Closure (merge_env hol_baseProg_env_14 init_env) (implode (lit "v5"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "foldr")))),
                Fun (implode (lit "v4"))
                  (Mat (Ident («namespace».Short (implode (lit "v4"))))
                    [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                        Fun (implode (lit "v1"))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "Map"))
                                          («namespace».Short (implode (lit "insert")))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v2")))]))])],
            Ident («namespace».Short (implode (lit "fempty_1")))],
        Ident («namespace».Short (implode (lit "v5")))])

/- HOL4: hol_baseProg_env_15 = write «alist_to_fmap_2» alist_to_fmap_2_v hol_baseProg_env_14 -/
def hol_baseProg_env_15 : sem_env v :=
  write (implode (lit "alist_to_fmap_2")) alist_to_fmap_2_v hol_baseProg_env_14

/- HOL4: fupdate_v =
  Closure (merge_env hol_baseProg_env_15 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v3»)]; Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def fupdate_v : v :=
  Closure (merge_env hol_baseProg_env_15 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "insert")))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: hol_baseProg_env_16 = write «fupdate» fupdate_v hol_baseProg_env_15 -/
def hol_baseProg_env_16 : sem_env v := write (implode (lit "fupdate")) fupdate_v hol_baseProg_env_15

/- HOL4: fupdate_1_v =
  Closure (merge_env hol_baseProg_env_16 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v3»)]; Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def fupdate_1_v : v :=
  Closure (merge_env hol_baseProg_env_16 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "insert")))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: hol_baseProg_env_17 = write «fupdate_1» fupdate_1_v hol_baseProg_env_16 -/
def hol_baseProg_env_17 : sem_env v := write (implode (lit "fupdate_1")) fupdate_1_v hol_baseProg_env_16

/- HOL4: fupdate_2_v =
  Closure (merge_env hol_baseProg_env_17 init_env) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Long «Map» (Short «insert»)); Var (Short «v3»)]; Var (Short «v2»)];
               Var (Short «v1»)])])) -/
def fupdate_2_v : v :=
  Closure (merge_env hol_baseProg_env_17 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "Map")) («namespace».Short (implode (lit "insert")))),
                        Ident («namespace».Short (implode (lit "v3")))],
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: hol_baseProg_env_18 = write «fupdate_2» fupdate_2_v hol_baseProg_env_17 -/
def hol_baseProg_env_18 : sem_env v := write (implode (lit "fupdate_2")) fupdate_2_v hol_baseProg_env_17

/- HOL4: finite_map_fupdate_list_v =
  Recclosure (merge_env hol_baseProg_env_18 init_env)
    [(«finite_map_fupdate_list»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Opapp
               [App Opapp
                  [Var (Short «finite_map_fupdate_list»);
                   App Opapp [App Opapp [Var (Short «fupdate»); Var (Short «v3»)]; Var (Short «v2»)]]; Var (Short «v1»)])]))]
    «finite_map_fupdate_list» -/
def finite_map_fupdate_list_v : v :=
  Recclosure (merge_env hol_baseProg_env_18 init_env)
    [(implode (lit "finite_map_fupdate_list"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "finite_map_fupdate_list"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "fupdate"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    Ident («namespace».Short (implode (lit "v1")))])]))]
    (implode (lit "finite_map_fupdate_list"))

/- HOL4: hol_baseProg_env_19 = write «finite_map_fupdate_list» finite_map_fupdate_list_v hol_baseProg_env_18 -/
def hol_baseProg_env_19 : sem_env v :=
  write (implode (lit "finite_map_fupdate_list")) finite_map_fupdate_list_v hol_baseProg_env_18

/- HOL4: alist_adelkey_v =
  Closure (merge_env hol_baseProg_env_19 init_env) «v3»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «filter»));
              Fun «v1»
                (App (Arith Not BoolT)
                   [App Equality [App Opapp [Var (Short «fst»); Var (Short «v1»)]; Var (Short «v3»)]])];
           Var (Short «v2»)])) -/
def alist_adelkey_v : v :=
  Closure (merge_env hol_baseProg_env_19 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "filter")))),
              Fun (implode (lit "v1"))
                (App (Arith ast.Not BoolT)
                  [App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "fst"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v3")))]])],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: hol_baseProg_env_20 = write «alist_adelkey» alist_adelkey_v hol_baseProg_env_19 -/
def hol_baseProg_env_20 : sem_env v :=
  write (implode (lit "alist_adelkey")) alist_adelkey_v hol_baseProg_env_19

/- HOL4: misc_make_even_v =
  Closure (merge_env hol_baseProg_env_20 init_env) «v1»
    (If (App Opapp [Var (Short «even»); Var (Short «v1»)]) (Var (Short «v1»))
       (App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)])) -/
def misc_make_even_v : v :=
  Closure (merge_env hol_baseProg_env_20 init_env) (implode (lit "v1"))
    (If (App Opapp [Ident («namespace».Short (implode (lit "even"))), Ident («namespace».Short (implode (lit "v1")))])
      (Ident («namespace».Short (implode (lit "v1"))))
      (App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))]))

/- HOL4: hol_baseProg_env_21 = write «misc_make_even» misc_make_even_v hol_baseProg_env_20 -/
def hol_baseProg_env_21 : sem_env v :=
  write (implode (lit "misc_make_even")) misc_make_even_v hol_baseProg_env_20

/- HOL4: bool_in_v =
  Closure (merge_env hol_baseProg_env_21 init_env) «v2_x_»
    (Fun «v1» (App Opapp [Var (Short «v1»); Var (Short «v2_x_»)])) -/
def bool_in_v : v :=
  Closure (merge_env hol_baseProg_env_21 init_env) (implode (lit "v2_x_"))
    (Fun (implode (lit "v1"))
      (App Opapp [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2_x_")))]))

/- HOL4: hol_baseProg_env_22 = write «bool_in» bool_in_v hol_baseProg_env_21 -/
def hol_baseProg_env_22 : sem_env v := write (implode (lit "bool_in")) bool_in_v hol_baseProg_env_21

/- HOL4: misc_anub_v =
  Recclosure (merge_env hol_baseProg_env_22 init_env)
    [(«misc_anub»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v4»))
               [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                 If
                   (App Opapp
                      [App Opapp [Var (Short «bool_in»); Var (Short «v2»)];
                       App Opapp [Var (Short «list_list_to_set»); Var (Short «v6»)]])
                   (App Opapp [App Opapp [Var (Short «misc_anub»); Var (Short «v3»)]; Var (Short «v6»)])
                   (Con (SOME (Short «::»))
                      [Con NONE [Var (Short «v2»); Var (Short «v1»)];
                       App Opapp
                         [App Opapp [Var (Short «misc_anub»); Var (Short «v3»)];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v6»)]]]))])]))] «misc_anub» -/
def misc_anub_v : v :=
  Recclosure (merge_env hol_baseProg_env_22 init_env)
    [(implode (lit "misc_anub"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      If
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "bool_in"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "list_list_to_set"))),
                                Ident («namespace».Short (implode (lit "v6")))]])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "misc_anub"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v6")))])
                        (Con (some («namespace».Short (implode (lit "::"))))
                          [Con none
                              [Ident («namespace».Short (implode (lit "v2"))),
                                Ident («namespace».Short (implode (lit "v1")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "misc_anub"))),
                                    Ident («namespace».Short (implode (lit "v3")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v6")))]]]))])]))]
    (implode (lit "misc_anub"))

/- HOL4: hol_baseProg_env_23 = write «misc_anub» misc_anub_v hol_baseProg_env_22 -/
def hol_baseProg_env_23 : sem_env v := write (implode (lit "misc_anub")) misc_anub_v hol_baseProg_env_22

/- HOL4: hol_baseProg_env_24 =
  write_cons «Bs» (3,TypeStamp «Bs» 50 3)
    (write_cons «Bn» (2,TypeStamp «Bn» 50 2)
       (write_cons «Ls» (1,TypeStamp «Ls» 50 1) (write_cons «Ln» (0,TypeStamp «Ln» 50 0) hol_baseProg_env_23))) -/
def hol_baseProg_env_24 : sem_env v :=
  write_cons (implode (lit "Bs")) (3, TypeStamp (implode (lit "Bs")) 50 3)
    (write_cons (implode (lit "Bn")) (2, TypeStamp (implode (lit "Bn")) 50 2)
      (write_cons (implode (lit "Ls")) (1, TypeStamp (implode (lit "Ls")) 50 1)
        (write_cons (implode (lit "Ln")) (0, TypeStamp (implode (lit "Ln")) 50 0) hol_baseProg_env_23)))

/- HOL4: sptree_lookup_v =
  Recclosure (merge_env hol_baseProg_env_24 init_env)
    [(«sptree_lookup»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
               (Con (SOME (Short «Some»)) [Var (Short «v1»)]) (Con (SOME (Short «None»)) []));
            (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
             If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
               (App Opapp
                  [App Opapp
                     [Var (Short «sptree_lookup»);
                      App (Arith (Div RoundDown) IntT)
                        [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»))); Lit (IntLit 2)]];
                   If (App Opapp [Var (Short «even»); Var (Short «v7»)]) (Var (Short «v3»)) (Var (Short «v2»))]));
            (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
             If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
               (Con (SOME (Short «Some»)) [Var (Short «v5»)])
               (App Opapp
                  [App Opapp
                     [Var (Short «sptree_lookup»);
                      App (Arith (Div RoundDown) IntT)
                        [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                              (Var (Short «k»))); Lit (IntLit 2)]];
                   If (App Opapp [Var (Short «even»); Var (Short «v7»)]) (Var (Short «v6»)) (Var (Short «v4»))]))]))]
    «sptree_lookup» -/
def sptree_lookup_v : v :=
  Recclosure (merge_env hol_baseProg_env_24 init_env)
    [(implode (lit "sptree_lookup"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v1")))])
                  (Con (some («namespace».Short (implode (lit "None")))) [])),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "None")))) [])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                          App (Arith (ast.Div RoundDown) IntT)
                            [Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                              Lit (IntLit (int_of_num 2))]],
                      If
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "even"))),
                            Ident («namespace».Short (implode (lit "v7")))])
                        (Ident («namespace».Short (implode (lit "v3"))))
                        (Ident («namespace».Short (implode (lit "v2"))))])),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                  (Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "v5")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                          App (Arith (ast.Div RoundDown) IntT)
                            [Let (some (implode (lit "k")))
                                (App (Arith ast.Sub IntT)
                                  [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                (If
                                  (App (Test (Compare Lt) IntT)
                                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                              Lit (IntLit (int_of_num 2))]],
                      If
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "even"))),
                            Ident («namespace».Short (implode (lit "v7")))])
                        (Ident («namespace».Short (implode (lit "v6"))))
                        (Ident («namespace».Short (implode (lit "v4"))))]))]))]
    (implode (lit "sptree_lookup"))

/- HOL4: hol_baseProg_env_25 = write «sptree_lookup» sptree_lookup_v hol_baseProg_env_24 -/
def hol_baseProg_env_25 : sem_env v :=
  write (implode (lit "sptree_lookup")) sptree_lookup_v hol_baseProg_env_24

/- HOL4: misc_lookup_any_v =
  Closure (merge_env hol_baseProg_env_25 init_env) «v4»
    (Fun «v3»
       (Fun «v2»
          (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v4»)]; Var (Short «v3»)])
             [(Pcon (SOME (Short «None»)) [],Var (Short «v2»));
              (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]))) -/
def misc_lookup_any_v : v :=
  Closure (merge_env hol_baseProg_env_25 init_env) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v2"))
        (Mat
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                  Ident («namespace».Short (implode (lit "v4")))],
              Ident («namespace».Short (implode (lit "v3")))])
          [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v2")))),
            (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
              Ident («namespace».Short (implode (lit "v1"))))])))

/- HOL4: hol_baseProg_env_26 = write «misc_lookup_any» misc_lookup_any_v hol_baseProg_env_25 -/
def hol_baseProg_env_26 : sem_env v :=
  write (implode (lit "misc_lookup_any")) misc_lookup_any_v hol_baseProg_env_25

/- HOL4: misc_the_v =
  Closure (merge_env hol_baseProg_env_26 init_env) «v3»
    (Fun «v2»
       (Mat (Var (Short «v2»))
          [(Pcon (SOME (Short «None»)) [],Var (Short «v3»)); (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])) -/
def misc_the_v : v :=
  Closure (merge_env hol_baseProg_env_26 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat (Ident («namespace».Short (implode (lit "v2"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Ident («namespace».Short (implode (lit "v3")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Ident («namespace».Short (implode (lit "v1"))))]))

/- HOL4: hol_baseProg_env_27 = write «misc_the» misc_the_v hol_baseProg_env_26 -/
def hol_baseProg_env_27 : sem_env v := write (implode (lit "misc_the")) misc_the_v hol_baseProg_env_26

/- HOL4: sum_isl_v =
  Closure (merge_env hol_baseProg_env_27 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Inr»)) [Pvar «v2»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def sum_isl_v : v :=
  Closure (merge_env hol_baseProg_env_27 init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: hol_baseProg_env_28 = write «sum_isl» sum_isl_v hol_baseProg_env_27 -/
def hol_baseProg_env_28 : sem_env v := write (implode (lit "sum_isl")) sum_isl_v hol_baseProg_env_27

/- HOL4: sum_isr_v =
  Closure (merge_env hol_baseProg_env_28 init_env) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Inr»)) [Pvar «v2»],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def sum_isr_v : v :=
  Closure (merge_env hol_baseProg_env_28 init_env) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: hol_baseProg_env_29 = write «sum_isr» sum_isr_v hol_baseProg_env_28 -/
def hol_baseProg_env_29 : sem_env v := write (implode (lit "sum_isr")) sum_isr_v hol_baseProg_env_28

/- HOL4: option_is_none_v =
  Closure (merge_env hol_baseProg_env_29 init_env) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «None»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Short «Some»)) [Pvar «v1»],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def option_is_none_v : v :=
  Closure (merge_env hol_baseProg_env_29 init_env) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])

/- HOL4: hol_baseProg_env_30 = write «option_is_none» option_is_none_v hol_baseProg_env_29 -/
def hol_baseProg_env_30 : sem_env v :=
  write (implode (lit "option_is_none")) option_is_none_v hol_baseProg_env_29

/- HOL4: pair__v =
  Closure (merge_env hol_baseProg_env_30 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (Con NONE
             [App Opapp [Var (Short «v1»); App Opapp [Var (Short «fst»); Var (Short «v3»)]];
              App Opapp [Var (Short «v2»); App Opapp [Var (Short «snd»); Var (Short «v3»)]]]))) -/
def pair__v : v :=
  Closure (merge_env hol_baseProg_env_30 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (Con none
          [App Opapp
              [Ident («namespace».Short (implode (lit "v1"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v3")))]],
            App Opapp
              [Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "snd"))), Ident («namespace».Short (implode (lit "v3")))]]])))

/- HOL4: hol_baseProg_env_31 = write «pair_» pair__v hol_baseProg_env_30 -/
def hol_baseProg_env_31 : sem_env v := write (implode (lit "pair_")) pair__v hol_baseProg_env_30

/- HOL4: option_option_bind_2_v =
  Closure (merge_env hol_baseProg_env_31 init_env) «v3»
    (Fun «v2»
       (Mat (Var (Short «v3»))
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],App Opapp [Var (Short «v2»); Var (Short «v1»)])])) -/
def option_option_bind_2_v : v :=
  Closure (merge_env hol_baseProg_env_31 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v2"))
      (Mat (Ident («namespace».Short (implode (lit "v3"))))
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: hol_baseProg_env_32 = write «option_option_bind_2» option_option_bind_2_v hol_baseProg_env_31 -/
def hol_baseProg_env_32 : sem_env v :=
  write (implode (lit "option_option_bind_2")) option_option_bind_2_v hol_baseProg_env_31

/- HOL4: pair_lex_v =
  Closure (merge_env hol_baseProg_env_32 init_env) «v7»
    (Fun «v8»
       (Fun «v6»
          (Mat (Var (Short «v6»))
             [(Pcon NONE [Pvar «v5»; Pvar «v4»],
               Fun «v3»
                 (Mat (Var (Short «v3»))
                    [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                      Log Orelse (App Opapp [App Opapp [Var (Short «v7»); Var (Short «v5»)]; Var (Short «v2»)])
                        (Log Andalso (App Equality [Var (Short «v5»); Var (Short «v2»)])
                           (App Opapp [App Opapp [Var (Short «v8»); Var (Short «v4»)]; Var (Short «v1»)])))]))]))) -/
def pair_lex_v : v :=
  Closure (merge_env hol_baseProg_env_32 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v6"))
        (Mat (Ident («namespace».Short (implode (lit "v6"))))
          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              Fun (implode (lit "v3"))
                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      Log Orelse
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "v7"))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v2")))])
                        (Log Andalso
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v2")))])
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "v8"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v1")))])))]))])))

/- HOL4: hol_baseProg_env_33 = write «pair_lex» pair_lex_v hol_baseProg_env_32 -/
def hol_baseProg_env_33 : sem_env v := write (implode (lit "pair_lex")) pair_lex_v hol_baseProg_env_32

/- HOL4: sptree_insert_v =
  Recclosure (merge_env hol_baseProg_env_33 init_env)
    [(«sptree_insert»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «Ln»)) [],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Ls»)) [Var (Short «v8»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bn»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]; Con (SOME (Short «Ln»)) []])
                     (Con (SOME (Short «Bn»))
                        [Con (SOME (Short «Ln»)) [];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]])));
               (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Ls»)) [Var (Short «v8»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bs»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]; Var (Short «v1»); Con (SOME (Short «Ln»)) []])
                     (Con (SOME (Short «Bs»))
                        [Con (SOME (Short «Ln»)) []; Var (Short «v1»);
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]])));
               (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Bs»)) [Var (Short «v3»); Var (Short «v8»); Var (Short «v2»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bn»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v3»)]; Var (Short «v2»)])
                     (Con (SOME (Short «Bn»))
                        [Var (Short «v3»);
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v2»)]])));
               (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Bs»)) [Var (Short «v6»); Var (Short «v8»); Var (Short «v4»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bs»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»)])
                     (Con (SOME (Short «Bs»))
                        [Var (Short «v6»); Var (Short «v5»);
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v4»)]])))])))] «sptree_insert» -/
def sptree_insert_v : v :=
  Recclosure (merge_env hol_baseProg_env_33 init_env)
    [(implode (lit "sptree_insert"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Ls"))))
                      [Ident («namespace».Short (implode (lit "v8")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []],
                          Con (some («namespace».Short (implode (lit "Ln")))) []])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ln")))) [],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []]]))),
                (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Ls"))))
                      [Ident («namespace».Short (implode (lit "v8")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []],
                          Ident («namespace».Short (implode (lit "v1"))),
                          Con (some («namespace».Short (implode (lit "Ln")))) []])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [Con (some («namespace».Short (implode (lit "Ln")))) [],
                          Ident («namespace».Short (implode (lit "v1"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []]]))),
                (Pcon (some («namespace».Short (implode (lit "Bn"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Bs"))))
                      [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v8"))),
                        Ident («namespace».Short (implode (lit "v2")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v2")))])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v2")))]]))),
                (Pcon (some («namespace».Short (implode (lit "Bs"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Bs"))))
                      [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v8"))),
                        Ident («namespace».Short (implode (lit "v4")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4")))])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v4")))]])))])))]
    (implode (lit "sptree_insert"))

/- HOL4: hol_baseProg_env_34 = write «sptree_insert» sptree_insert_v hol_baseProg_env_33 -/
def hol_baseProg_env_34 : sem_env v :=
  write (implode (lit "sptree_insert")) sptree_insert_v hol_baseProg_env_33

/- HOL4: sptree_list_to_num_set_v =
  Recclosure (merge_env hol_baseProg_env_34 init_env)
    [(«sptree_list_to_num_set»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ln»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp [App Opapp [Var (Short «sptree_insert»); Var (Short «v2»)]; Con NONE []];
             App Opapp [Var (Short «sptree_list_to_num_set»); Var (Short «v1»)]])])] «sptree_list_to_num_set» -/
def sptree_list_to_num_set_v : v :=
  Recclosure (merge_env hol_baseProg_env_34 init_env)
    [(implode (lit "sptree_list_to_num_set"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Ln")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_insert"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      Con none []],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_list_to_num_set"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "sptree_list_to_num_set"))

/- HOL4: hol_baseProg_env_35 = write «sptree_list_to_num_set» sptree_list_to_num_set_v hol_baseProg_env_34 -/
def hol_baseProg_env_35 : sem_env v :=
  write (implode (lit "sptree_list_to_num_set")) sptree_list_to_num_set_v hol_baseProg_env_34

/- HOL4: sptree_spt_center_v =
  Closure (merge_env hol_baseProg_env_35 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Ls»)) [Pvar «v1»],Con (SOME (Short «Some»)) [Var (Short «v1»)]);
        (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Con (SOME (Short «Some»)) [Var (Short «v5»)])]) -/
def sptree_spt_center_v : v :=
  Closure (merge_env hol_baseProg_env_35 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v1")))]),
        (Pcon (some («namespace».Short (implode (lit "Bn")))) [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Bs"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v5")))])])

/- HOL4: hol_baseProg_env_36 = write «sptree_spt_center» sptree_spt_center_v hol_baseProg_env_35 -/
def hol_baseProg_env_36 : sem_env v :=
  write (implode (lit "sptree_spt_center")) sptree_spt_center_v hol_baseProg_env_35

/- HOL4: sptree_spt_left_v =
  Closure (merge_env hol_baseProg_env_36 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
        (Pcon (SOME (Short «Ls»)) [Pvar «v1»],Con (SOME (Short «Ln»)) []);
        (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],Var (Short «v3»));
        (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Var (Short «v6»))]) -/
def sptree_spt_left_v : v :=
  Closure (merge_env hol_baseProg_env_36 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
          Con (some («namespace».Short (implode (lit "Ln")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Ln")))) []),
        (Pcon (some («namespace».Short (implode (lit "Bn")))) [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Ident («namespace».Short (implode (lit "v3")))),
        (Pcon (some («namespace».Short (implode (lit "Bs"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Ident («namespace».Short (implode (lit "v6"))))])

/- HOL4: hol_baseProg_env_37 = write «sptree_spt_left» sptree_spt_left_v hol_baseProg_env_36 -/
def hol_baseProg_env_37 : sem_env v :=
  write (implode (lit "sptree_spt_left")) sptree_spt_left_v hol_baseProg_env_36

/- HOL4: sptree_spt_right_v =
  Closure (merge_env hol_baseProg_env_37 init_env) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
        (Pcon (SOME (Short «Ls»)) [Pvar «v1»],Con (SOME (Short «Ln»)) []);
        (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],Var (Short «v2»));
        (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Var (Short «v4»))]) -/
def sptree_spt_right_v : v :=
  Closure (merge_env hol_baseProg_env_37 init_env) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
          Con (some («namespace».Short (implode (lit "Ln")))) []),
        (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Ln")))) []),
        (Pcon (some («namespace».Short (implode (lit "Bn")))) [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Ident («namespace».Short (implode (lit "v2")))),
        (Pcon (some («namespace».Short (implode (lit "Bs"))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Ident («namespace».Short (implode (lit "v4"))))])

/- HOL4: hol_baseProg_env_38 = write «sptree_spt_right» sptree_spt_right_v hol_baseProg_env_37 -/
def hol_baseProg_env_38 : sem_env v :=
  write (implode (lit "sptree_spt_right")) sptree_spt_right_v hol_baseProg_env_37

/- HOL4: sptree_subspt_v =
  Recclosure (merge_env hol_baseProg_env_38 init_env)
    [(«sptree_subspt»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «Ln»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
            (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
             App Equality
               [App Opapp [Var (Short «sptree_spt_center»); Var (Short «v8»)];
                Con (SOME (Short «Some»)) [Var (Short «v1»)]]);
            (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
             Log Andalso
               (App Opapp
                  [App Opapp [Var (Short «sptree_subspt»); Var (Short «v3»)];
                   App Opapp [Var (Short «sptree_spt_left»); Var (Short «v8»)]])
               (App Opapp
                  [App Opapp [Var (Short «sptree_subspt»); Var (Short «v2»)];
                   App Opapp [Var (Short «sptree_spt_right»); Var (Short «v8»)]]));
            (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
             Log Andalso
               (Log Andalso
                  (App Equality
                     [App Opapp [Var (Short «sptree_spt_center»); Var (Short «v8»)];
                      Con (SOME (Short «Some»)) [Var (Short «v5»)]])
                  (App Opapp
                     [App Opapp [Var (Short «sptree_subspt»); Var (Short «v6»)];
                      App Opapp [Var (Short «sptree_spt_left»); Var (Short «v8»)]]))
               (App Opapp
                  [App Opapp [Var (Short «sptree_subspt»); Var (Short «v4»)];
                   App Opapp [Var (Short «sptree_spt_right»); Var (Short «v8»)]]))]))] «sptree_subspt» -/
def sptree_subspt_v : v :=
  Recclosure (merge_env hol_baseProg_env_38 init_env)
    [(implode (lit "sptree_subspt"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                App Equality
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "sptree_spt_center"))),
                        Ident («namespace».Short (implode (lit "v8")))],
                    Con (some («namespace».Short (implode (lit "Some"))))
                      [Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Log Andalso
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_subspt"))),
                          Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_spt_left"))),
                          Ident («namespace».Short (implode (lit "v8")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_subspt"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_spt_right"))),
                          Ident («namespace».Short (implode (lit "v8")))]])),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Log Andalso
                  (Log Andalso
                    (App Equality
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_spt_center"))),
                            Ident («namespace».Short (implode (lit "v8")))],
                        Con (some («namespace».Short (implode (lit "Some"))))
                          [Ident («namespace».Short (implode (lit "v5")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_subspt"))),
                            Ident («namespace».Short (implode (lit "v6")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_spt_left"))),
                            Ident («namespace».Short (implode (lit "v8")))]]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_subspt"))),
                          Ident («namespace».Short (implode (lit "v4")))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "sptree_spt_right"))),
                          Ident («namespace».Short (implode (lit "v8")))]]))]))]
    (implode (lit "sptree_subspt"))

/- HOL4: hol_baseProg_env_39 = write «sptree_subspt» sptree_subspt_v hol_baseProg_env_38 -/
def hol_baseProg_env_39 : sem_env v :=
  write (implode (lit "sptree_subspt")) sptree_subspt_v hol_baseProg_env_38

/- HOL4: sptree_mk_bn_v =
  Closure (merge_env hol_baseProg_env_39 init_env) «v13»
    (Fun «v14»
       (Mat (Var (Short «v13»))
          [(Pcon (SOME (Short «Ln»)) [],
            Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
               (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                Con (SOME (Short «Bn»)) [Con (SOME (Short «Ln»)) []; Con (SOME (Short «Ls»)) [Var (Short «v1»)]]);
               (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
                Con (SOME (Short «Bn»))
                  [Con (SOME (Short «Ln»)) []; Con (SOME (Short «Bn»)) [Var (Short «v3»); Var (Short «v2»)]]);
               (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                Con (SOME (Short «Bn»))
                  [Con (SOME (Short «Ln»)) [];
                   Con (SOME (Short «Bs»)) [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»)]])]);
           (Pcon (SOME (Short «Ls»)) [Pvar «v7»],
            Con (SOME (Short «Bn»)) [Con (SOME (Short «Ls»)) [Var (Short «v7»)]; Var (Short «v14»)]);
           (Pcon (SOME (Short «Bn»)) [Pvar «v9»; Pvar «v8»],
            Con (SOME (Short «Bn»)) [Con (SOME (Short «Bn»)) [Var (Short «v9»); Var (Short «v8»)]; Var (Short «v14»)]);
           (Pcon (SOME (Short «Bs»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
            Con (SOME (Short «Bn»))
              [Con (SOME (Short «Bs»)) [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»)]; Var (Short «v14»)])])) -/
def sptree_mk_bn_v : v :=
  Closure (merge_env hol_baseProg_env_39 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Mat (Ident («namespace».Short (implode (lit "v13"))))
        [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
            Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                  Con (some («namespace».Short (implode (lit "Ln")))) []),
                (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Short (implode (lit "Bn"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon (some («namespace».Short (implode (lit "Bs"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Con (some («namespace».Short (implode (lit "Bn"))))
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4")))]])]),
          (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v7"))],
            Con (some («namespace».Short (implode (lit "Bn"))))
              [Con (some («namespace».Short (implode (lit "Ls")))) [Ident («namespace».Short (implode (lit "v7")))],
                Ident («namespace».Short (implode (lit "v14")))]),
          (Pcon (some («namespace».Short (implode (lit "Bn")))) [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Con (some («namespace».Short (implode (lit "Bn"))))
              [Con (some («namespace».Short (implode (lit "Bn"))))
                  [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))],
                Ident («namespace».Short (implode (lit "v14")))]),
          (Pcon (some («namespace».Short (implode (lit "Bs"))))
              [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
            Con (some («namespace».Short (implode (lit "Bn"))))
              [Con (some («namespace».Short (implode (lit "Bs"))))
                  [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                    Ident («namespace».Short (implode (lit "v10")))],
                Ident («namespace».Short (implode (lit "v14")))])]))

/- HOL4: hol_baseProg_env_40 = write «sptree_mk_bn» sptree_mk_bn_v hol_baseProg_env_39 -/
def hol_baseProg_env_40 : sem_env v := write (implode (lit "sptree_mk_bn")) sptree_mk_bn_v hol_baseProg_env_39

/- HOL4: sptree_mk_bs_v =
  Closure (merge_env hol_baseProg_env_40 init_env) «v13»
    (Fun «v14»
       (Fun «v15»
          (Mat (Var (Short «v15»))
             [(Pcon (SOME (Short «Ln»)) [],
               Mat (Var (Short «v13»))
                 [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ls»)) [Var (Short «v14»)]);
                  (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                   Con (SOME (Short «Bs»))
                     [Con (SOME (Short «Ls»)) [Var (Short «v1»)]; Var (Short «v14»); Con (SOME (Short «Ln»)) []]);
                  (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
                   Con (SOME (Short «Bs»))
                     [Con (SOME (Short «Bn»)) [Var (Short «v3»); Var (Short «v2»)]; Var (Short «v14»);
                      Con (SOME (Short «Ln»)) []]);
                  (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                   Con (SOME (Short «Bs»))
                     [Con (SOME (Short «Bs»)) [Var (Short «v6»); Var (Short «v5»); Var (Short «v4»)]; Var (Short «v14»);
                      Con (SOME (Short «Ln»)) []])]);
              (Pcon (SOME (Short «Ls»)) [Pvar «v7»],
               Con (SOME (Short «Bs»))
                 [Var (Short «v13»); Var (Short «v14»); Con (SOME (Short «Ls»)) [Var (Short «v7»)]]);
              (Pcon (SOME (Short «Bn»)) [Pvar «v9»; Pvar «v8»],
               Con (SOME (Short «Bs»))
                 [Var (Short «v13»); Var (Short «v14»); Con (SOME (Short «Bn»)) [Var (Short «v9»); Var (Short «v8»)]]);
              (Pcon (SOME (Short «Bs»)) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
               Con (SOME (Short «Bs»))
                 [Var (Short «v13»); Var (Short «v14»);
                  Con (SOME (Short «Bs»)) [Var (Short «v12»); Var (Short «v11»); Var (Short «v10»)]])]))) -/
def sptree_mk_bs_v : v :=
  Closure (merge_env hol_baseProg_env_40 init_env) (implode (lit "v13"))
    (Fun (implode (lit "v14"))
      (Fun (implode (lit "v15"))
        (Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
              Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                    Con (some («namespace».Short (implode (lit "Ls"))))
                      [Ident («namespace».Short (implode (lit "v14")))]),
                  (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Ls"))))
                          [Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v14"))),
                        Con (some («namespace».Short (implode (lit "Ln")))) []]),
                  (Pcon (some («namespace».Short (implode (lit "Bn"))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Bn"))))
                          [Ident («namespace».Short (implode (lit "v3"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v14"))),
                        Con (some («namespace».Short (implode (lit "Ln")))) []]),
                  (Pcon (some («namespace».Short (implode (lit "Bs"))))
                      [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    Con (some («namespace».Short (implode (lit "Bs"))))
                      [Con (some («namespace».Short (implode (lit "Bs"))))
                          [Ident («namespace».Short (implode (lit "v6"))),
                            Ident («namespace».Short (implode (lit "v5"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v14"))),
                        Con (some («namespace».Short (implode (lit "Ln")))) []])]),
            (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v7"))],
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v14"))),
                  Con (some («namespace».Short (implode (lit "Ls"))))
                    [Ident («namespace».Short (implode (lit "v7")))]]),
            (Pcon (some («namespace».Short (implode (lit "Bn"))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v14"))),
                  Con (some («namespace».Short (implode (lit "Bn"))))
                    [Ident («namespace».Short (implode (lit "v9"))), Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon (some («namespace».Short (implode (lit "Bs"))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
              Con (some («namespace».Short (implode (lit "Bs"))))
                [Ident («namespace».Short (implode (lit "v13"))), Ident («namespace».Short (implode (lit "v14"))),
                  Con (some («namespace».Short (implode (lit "Bs"))))
                    [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11"))),
                      Ident («namespace».Short (implode (lit "v10")))]])])))

/- HOL4: hol_baseProg_env_41 = write «sptree_mk_bs» sptree_mk_bs_v hol_baseProg_env_40 -/
def hol_baseProg_env_41 : sem_env v := write (implode (lit "sptree_mk_bs")) sptree_mk_bs_v hol_baseProg_env_40

/- HOL4: sptree_inter_eq_v =
  Recclosure (merge_env hol_baseProg_env_41 init_env)
    [(«sptree_inter_eq»,«v25»,
      Fun «v26»
        (Mat (Var (Short «v25»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v7»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                 If (App Equality [Var (Short «v7»); Var (Short «v1»)]) (Con (SOME (Short «Ls»)) [Var (Short «v7»)])
                   (Con (SOME (Short «Ln»)) []));
                (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                 If (App Equality [Var (Short «v7»); Var (Short «v5»)]) (Con (SOME (Short «Ls»)) [Var (Short «v7»)])
                   (Con (SOME (Short «Ln»)) []))]);
            (Pcon (SOME (Short «Bn»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v8»],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Bn»)) [Pvar «v10»; Pvar «v9»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v15»)]; Var (Short «v10»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v14»)]; Var (Short «v9»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v15»)]; Var (Short «v13»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v14»)]; Var (Short «v11»)]])]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Ls»)) [Pvar «v16»],
                 If (App Equality [Var (Short «v16»); Var (Short «v23»)]) (Con (SOME (Short «Ls»)) [Var (Short «v23»)])
                   (Con (SOME (Short «Ln»)) []));
                (Pcon (SOME (Short «Bn»)) [Pvar «v18»; Pvar «v17»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v24»)]; Var (Short «v18»)]];
                    App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v22»)]; Var (Short «v17»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                 If (App Equality [Var (Short «v20»); Var (Short «v23»)])
                   (App Opapp
                      [App Opapp
                         [App Opapp
                            [Var (Short «sptree_mk_bs»);
                             App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v24»)]; Var (Short «v21»)]];
                          Var (Short «v23»)];
                       App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v22»)]; Var (Short «v19»)]])
                   (App Opapp
                      [App Opapp
                         [Var (Short «sptree_mk_bn»);
                          App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v24»)]; Var (Short «v21»)]];
                       App Opapp [App Opapp [Var (Short «sptree_inter_eq»); Var (Short «v22»)]; Var (Short «v19»)]]))])]))]
    «sptree_inter_eq» -/
def sptree_inter_eq_v : v :=
  Recclosure (merge_env hol_baseProg_env_41 init_env)
    [(implode (lit "sptree_inter_eq"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Mat (Ident («namespace».Short (implode (lit "v25"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                      If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Ident («namespace».Short (implode (lit "v1")))])
                        (Con (some («namespace».Short (implode (lit "Ls"))))
                          [Ident («namespace».Short (implode (lit "v7")))])
                        (Con (some («namespace».Short (implode (lit "Ln")))) [])),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Ident («namespace».Short (implode (lit "v5")))])
                        (Con (some («namespace».Short (implode (lit "Ls"))))
                          [Ident («namespace».Short (implode (lit "v7")))])
                        (Con (some («namespace».Short (implode (lit "Ln")))) []))]),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v8"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v10")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v9")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v13")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v11")))]])]),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v16"))],
                      If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v16"))),
                            Ident («namespace».Short (implode (lit "v23")))])
                        (Con (some («namespace».Short (implode (lit "Ls"))))
                          [Ident («namespace».Short (implode (lit "v23")))])
                        (Con (some («namespace».Short (implode (lit "Ln")))) [])),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v18")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v17")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v20"))),
                            Ident («namespace».Short (implode (lit "v23")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                            Ident («namespace».Short (implode (lit "v24")))],
                                        Ident («namespace».Short (implode (lit "v21")))]],
                                Ident («namespace».Short (implode (lit "v23")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                    Ident («namespace».Short (implode (lit "v22")))],
                                Ident («namespace».Short (implode (lit "v19")))]])
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                        Ident («namespace».Short (implode (lit "v24")))],
                                    Ident («namespace».Short (implode (lit "v21")))]],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "sptree_inter_eq"))),
                                    Ident («namespace».Short (implode (lit "v22")))],
                                Ident («namespace».Short (implode (lit "v19")))]]))])]))]
    (implode (lit "sptree_inter_eq"))

/- HOL4: hol_baseProg_env_42 = write «sptree_inter_eq» sptree_inter_eq_v hol_baseProg_env_41 -/
def hol_baseProg_env_42 : sem_env v :=
  write (implode (lit "sptree_inter_eq")) sptree_inter_eq_v hol_baseProg_env_41

/- HOL4: sptree_map_v =
  Recclosure (merge_env hol_baseProg_env_42 init_env)
    [(«sptree_map»,«v7»,
      Fun «v8»
        (Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
             Con (SOME (Short «Ls»)) [App Opapp [Var (Short «v7»); Var (Short «v1»)]]);
            (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
             Con (SOME (Short «Bn»))
               [App Opapp [App Opapp [Var (Short «sptree_map»); Var (Short «v7»)]; Var (Short «v3»)];
                App Opapp [App Opapp [Var (Short «sptree_map»); Var (Short «v7»)]; Var (Short «v2»)]]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
             Con (SOME (Short «Bs»))
               [App Opapp [App Opapp [Var (Short «sptree_map»); Var (Short «v7»)]; Var (Short «v6»)];
                App Opapp [Var (Short «v7»); Var (Short «v5»)];
                App Opapp [App Opapp [Var (Short «sptree_map»); Var (Short «v7»)]; Var (Short «v4»)]])]))] «sptree_map» -/
def sptree_map_v : v :=
  Recclosure (merge_env hol_baseProg_env_42 init_env)
    [(implode (lit "sptree_map"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "Ls"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Con (some («namespace».Short (implode (lit "Bn"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_map"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v3")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_map"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v2")))]]),
              (Pcon (some («namespace».Short (implode (lit "Bs"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Bs"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_map"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v6")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v5")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_map"))),
                            Ident («namespace».Short (implode (lit "v7")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "sptree_map"))

/- HOL4: hol_baseProg_env_43 = write «sptree_map» sptree_map_v hol_baseProg_env_42 -/
def hol_baseProg_env_43 : sem_env v := write (implode (lit "sptree_map")) sptree_map_v hol_baseProg_env_42

/- HOL4: sptree_difference_v =
  Recclosure (merge_env hol_baseProg_env_43 init_env)
    [(«sptree_difference»,«v25»,
      Fun «v26»
        (Mat (Var (Short «v25»))
           [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ln»)) []);
            (Pcon (SOME (Short «Ls»)) [Pvar «v7»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Ls»)) [Var (Short «v7»)]);
                (Pcon (SOME (Short «Ls»)) [Pvar «v1»],Con (SOME (Short «Ln»)) []);
                (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «Ls»)) [Var (Short «v7»)]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],Con (SOME (Short «Ln»)) [])]);
            (Pcon (SOME (Short «Bn»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],Con (SOME (Short «Bn»)) [Var (Short «v15»); Var (Short «v14»)]);
                (Pcon (SOME (Short «Ls»)) [Pvar «v8»],Con (SOME (Short «Bn»)) [Var (Short «v15»); Var (Short «v14»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v10»; Pvar «v9»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v15»)]; Var (Short «v10»)]];
                    App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v14»)]; Var (Short «v9»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v15»)]; Var (Short «v13»)]];
                    App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v14»)]; Var (Short «v11»)]])]);
            (Pcon (SOME (Short «Bs»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
             Mat (Var (Short «v26»))
               [(Pcon (SOME (Short «Ln»)) [],
                 Con (SOME (Short «Bs»)) [Var (Short «v24»); Var (Short «v23»); Var (Short «v22»)]);
                (Pcon (SOME (Short «Ls»)) [Pvar «v16»],Con (SOME (Short «Bn»)) [Var (Short «v24»); Var (Short «v22»)]);
                (Pcon (SOME (Short «Bn»)) [Pvar «v18»; Pvar «v17»],
                 App Opapp
                   [App Opapp
                      [App Opapp
                         [Var (Short «sptree_mk_bs»);
                          App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v24»)]; Var (Short «v18»)]];
                       Var (Short «v23»)];
                    App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v22»)]; Var (Short «v17»)]]);
                (Pcon (SOME (Short «Bs»)) [Pvar «v21»; Pvar «v20»; Pvar «v19»],
                 App Opapp
                   [App Opapp
                      [Var (Short «sptree_mk_bn»);
                       App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v24»)]; Var (Short «v21»)]];
                    App Opapp [App Opapp [Var (Short «sptree_difference»); Var (Short «v22»)]; Var (Short «v19»)]])])]))]
    «sptree_difference» -/
def sptree_difference_v : v :=
  Recclosure (merge_env hol_baseProg_env_43 init_env)
    [(implode (lit "sptree_difference"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Mat (Ident («namespace».Short (implode (lit "v25"))))
            [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                Con (some («namespace».Short (implode (lit "Ln")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v7"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))]),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) []),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Con (some («namespace».Short (implode (lit "Ls"))))
                        [Ident («namespace».Short (implode (lit "v7")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Con (some («namespace».Short (implode (lit "Ln")))) [])]),
              (Pcon (some («namespace».Short (implode (lit "Bn"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v26"))))
                  [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v8"))],
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Ident («namespace».Short (implode (lit "v15"))),
                          Ident («namespace».Short (implode (lit "v14")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v10")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                  Ident («namespace».Short (implode (lit "v14")))],
                              Ident («namespace».Short (implode (lit "v9")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                      Ident («namespace».Short (implode (lit "v15")))],
                                  Ident («namespace».Short (implode (lit "v13")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_difference"))),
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
                      Con (some («namespace».Short (implode (lit "Bn"))))
                        [Ident («namespace».Short (implode (lit "v24"))),
                          Ident («namespace».Short (implode (lit "v22")))]),
                    (Pcon (some («namespace».Short (implode (lit "Bn"))))
                        [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_mk_bs"))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                          Ident («namespace».Short (implode (lit "v24")))],
                                      Ident («namespace».Short (implode (lit "v18")))]],
                              Ident («namespace».Short (implode (lit "v23")))],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v17")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Bs"))))
                        [Pvar (implode (lit "v21")), Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "sptree_mk_bn"))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                      Ident («namespace».Short (implode (lit "v24")))],
                                  Ident («namespace».Short (implode (lit "v21")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "sptree_difference"))),
                                  Ident («namespace».Short (implode (lit "v22")))],
                              Ident («namespace».Short (implode (lit "v19")))]])])]))]
    (implode (lit "sptree_difference"))

/- HOL4: hol_baseProg_env_44 = write «sptree_difference» sptree_difference_v hol_baseProg_env_43 -/
def hol_baseProg_env_44 : sem_env v :=
  write (implode (lit "sptree_difference")) sptree_difference_v hol_baseProg_env_43

/- HOL4: sptree_insert_1_v =
  Recclosure (merge_env hol_baseProg_env_44 init_env)
    [(«sptree_insert_1»,«v7»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «Ln»)) [],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Ls»)) [Var (Short «v8»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bn»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]; Con (SOME (Short «Ln»)) []])
                     (Con (SOME (Short «Bn»))
                        [Con (SOME (Short «Ln»)) [];
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]])));
               (Pcon (SOME (Short «Ls»)) [Pvar «v1»],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Ls»)) [Var (Short «v8»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bs»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]; Var (Short «v1»); Con (SOME (Short «Ln»)) []])
                     (Con (SOME (Short «Bs»))
                        [Con (SOME (Short «Ln»)) []; Var (Short «v1»);
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Con (SOME (Short «Ln»)) []]])));
               (Pcon (SOME (Short «Bn»)) [Pvar «v3»; Pvar «v2»],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Bs»)) [Var (Short «v3»); Var (Short «v8»); Var (Short «v2»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bn»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v3»)]; Var (Short «v2»)])
                     (Con (SOME (Short «Bn»))
                        [Var (Short «v3»);
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v2»)]])));
               (Pcon (SOME (Short «Bs»)) [Pvar «v6»; Pvar «v5»; Pvar «v4»],
                If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
                  (Con (SOME (Short «Bs»)) [Var (Short «v6»); Var (Short «v8»); Var (Short «v4»)])
                  (If (App Opapp [Var (Short «even»); Var (Short «v7»)])
                     (Con (SOME (Short «Bs»))
                        [App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v6»)]; Var (Short «v5»); Var (Short «v4»)])
                     (Con (SOME (Short «Bs»))
                        [Var (Short «v6»); Var (Short «v5»);
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «sptree_insert_1»);
                                  App (Arith (Div RoundDown) IntT)
                                    [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»))); Lit (IntLit 2)]]; Var (Short «v8»)];
                            Var (Short «v4»)]])))])))] «sptree_insert_1» -/
def sptree_insert_1_v : v :=
  Recclosure (merge_env hol_baseProg_env_44 init_env)
    [(implode (lit "sptree_insert_1"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "Ln")))) [],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Ls"))))
                      [Ident («namespace».Short (implode (lit "v8")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []],
                          Con (some («namespace».Short (implode (lit "Ln")))) []])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [Con (some («namespace».Short (implode (lit "Ln")))) [],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []]]))),
                (Pcon (some («namespace».Short (implode (lit "Ls")))) [Pvar (implode (lit "v1"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Ls"))))
                      [Ident («namespace».Short (implode (lit "v8")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []],
                          Ident («namespace».Short (implode (lit "v1"))),
                          Con (some («namespace».Short (implode (lit "Ln")))) []])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [Con (some («namespace».Short (implode (lit "Ln")))) [],
                          Ident («namespace».Short (implode (lit "v1"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "Ln")))) []]]))),
                (Pcon (some («namespace».Short (implode (lit "Bn"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Bs"))))
                      [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v8"))),
                        Ident («namespace».Short (implode (lit "v2")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Ident («namespace».Short (implode (lit "v2")))])
                      (Con (some («namespace».Short (implode (lit "Bn"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v2")))]]))),
                (Pcon (some («namespace».Short (implode (lit "Bs"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
                    (Con (some («namespace».Short (implode (lit "Bs"))))
                      [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v8"))),
                        Ident («namespace».Short (implode (lit "v4")))])
                    (If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "even"))),
                          Ident («namespace».Short (implode (lit "v7")))])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v4")))])
                      (Con (some («namespace».Short (implode (lit "Bs"))))
                        [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v5"))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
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
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v4")))]])))])))]
    (implode (lit "sptree_insert_1"))

/- HOL4: hol_baseProg_env_45 = write «sptree_insert_1» sptree_insert_1_v hol_baseProg_env_44 -/
def hol_baseProg_env_45 : sem_env v :=
  write (implode (lit "sptree_insert_1")) sptree_insert_1_v hol_baseProg_env_44

/- HOL4: sptree_fromalist_v =
  Recclosure (merge_env hol_baseProg_env_45 init_env)
    [(«sptree_fromalist»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ln»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              App Opapp
                [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Var (Short «v1»)];
                 App Opapp [Var (Short «sptree_fromalist»); Var (Short «v3»)]])])])] «sptree_fromalist» -/
def sptree_fromalist_v : v :=
  Recclosure (merge_env hol_baseProg_env_45 init_env)
    [(implode (lit "sptree_fromalist"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Ln")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "sptree_fromalist"))

/- HOL4: hol_baseProg_env_46 = write «sptree_fromalist» sptree_fromalist_v hol_baseProg_env_45 -/
def hol_baseProg_env_46 : sem_env v :=
  write (implode (lit "sptree_fromalist")) sptree_fromalist_v hol_baseProg_env_45

/- HOL4: sorting_part_v =
  Recclosure (merge_env hol_baseProg_env_46 init_env)
    [(«sorting_part»,«v3»,
      Fun «v6»
        (Fun «v4»
           (Fun «v5»
              (Mat (Var (Short «v6»))
                 [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Var (Short «v5»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                   If (App Opapp [Var (Short «v3»); Var (Short «v2»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «sorting_part»); Var (Short «v3»)]; Var (Short «v1»)];
                            Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]]; Var (Short «v5»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp [App Opapp [Var (Short «sorting_part»); Var (Short «v3»)]; Var (Short «v1»)];
                            Var (Short «v4»)]; Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v5»)]]))]))))]
    «sorting_part» -/
def sorting_part_v : v :=
  Recclosure (merge_env hol_baseProg_env_46 init_env)
    [(implode (lit "sorting_part"), implode (lit "v3"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v4"))
            (Fun (implode (lit "v5"))
              (Mat (Ident («namespace».Short (implode (lit "v6"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con none
                      [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v5")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    If
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sorting_part"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v4")))]],
                          Ident («namespace».Short (implode (lit "v5")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "sorting_part"))),
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v5")))]]))]))))]
    (implode (lit "sorting_part"))

/- HOL4: hol_baseProg_env_47 = write «sorting_part» sorting_part_v hol_baseProg_env_46 -/
def hol_baseProg_env_47 : sem_env v := write (implode (lit "sorting_part")) sorting_part_v hol_baseProg_env_46

/- HOL4: sorting_partition_v =
  Closure (merge_env hol_baseProg_env_47 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp [App Opapp [Var (Short «sorting_part»); Var (Short «v1»)]; Var (Short «v2»)];
              Con (SOME (Short «[]»)) []]; Con (SOME (Short «[]»)) []])) -/
def sorting_partition_v : v :=
  Closure (merge_env hol_baseProg_env_47 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sorting_part"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "[]")))) []]))

/- HOL4: hol_baseProg_env_48 = write «sorting_partition» sorting_partition_v hol_baseProg_env_47 -/
def hol_baseProg_env_48 : sem_env v :=
  write (implode (lit "sorting_partition")) sorting_partition_v hol_baseProg_env_47

/- HOL4: int_bitwise_int_not_v =
  Closure (merge_env hol_baseProg_env_48 init_env) «v1»
    (App (Arith Sub IntT) [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v1»)]; Lit (IntLit 1)]) -/
def int_bitwise_int_not_v : v :=
  Closure (merge_env hol_baseProg_env_48 init_env) (implode (lit "v1"))
    (App (Arith ast.Sub IntT)
      [App (Arith ast.Sub IntT) [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v1")))],
        Lit (IntLit (int_of_num 1))])

/- HOL4: hol_baseProg_env_49 = write «int_bitwise_int_not» int_bitwise_int_not_v hol_baseProg_env_48 -/
def hol_baseProg_env_49 : sem_env v :=
  write (implode (lit "int_bitwise_int_not")) int_bitwise_int_not_v hol_baseProg_env_48

/- HOL4: int_bitwise_bits_of_num_v =
  Recclosure (merge_env hol_baseProg_env_49 init_env)
    [(«int_bitwise_bits_of_num»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
        (Con (SOME (Short «::»))
           [App Opapp [Var (Short «odd»); Var (Short «v1»)];
            App Opapp
              [Var (Short «int_bitwise_bits_of_num»);
               App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]]]))] «int_bitwise_bits_of_num» -/
def int_bitwise_bits_of_num_v : v :=
  Recclosure (merge_env hol_baseProg_env_49 init_env)
    [(implode (lit "int_bitwise_bits_of_num"), implode (lit "v1"),
        If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
          (Con (some («namespace».Short (implode (lit "[]")))) [])
          (Con (some («namespace».Short (implode (lit "::"))))
            [App Opapp
                [Ident («namespace».Short (implode (lit "odd"))), Ident («namespace».Short (implode (lit "v1")))],
              App Opapp
                [Ident («namespace».Short (implode (lit "int_bitwise_bits_of_num"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]]]))]
    (implode (lit "int_bitwise_bits_of_num"))

/- HOL4: hol_baseProg_env_50 = write «int_bitwise_bits_of_num» int_bitwise_bits_of_num_v hol_baseProg_env_49 -/
def hol_baseProg_env_50 : sem_env v :=
  write (implode (lit "int_bitwise_bits_of_num")) int_bitwise_bits_of_num_v hol_baseProg_env_49

/- HOL4: int_bitwise_bits_of_int_v =
  Closure (merge_env hol_baseProg_env_50 init_env) «v2»
    (If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 0)])
       (Con NONE
          [App Opapp
             [App Opapp [Var (Long «List» (Short «map»)); Fun «v1» (App (Arith Not BoolT) [Var (Short «v1»)])];
              App Opapp
                [Var (Short «int_bitwise_bits_of_num»); App Opapp [Var (Short «int_bitwise_int_not»); Var (Short «v2»)]]];
           App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])
       (Con NONE
          [App Opapp [Var (Short «int_bitwise_bits_of_num»); Var (Short «v2»)];
           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])) -/
def int_bitwise_bits_of_int_v : v :=
  Closure (merge_env hol_baseProg_env_50 init_env) (implode (lit "v2"))
    (If (App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
      (Con none
        [App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                  Fun (implode (lit "v1"))
                    (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v1")))])],
              App Opapp
                [Ident («namespace».Short (implode (lit "int_bitwise_bits_of_num"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "int_bitwise_int_not"))),
                      Ident («namespace».Short (implode (lit "v2")))]]],
          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]])
      (Con none
        [App Opapp
            [Ident («namespace».Short (implode (lit "int_bitwise_bits_of_num"))),
              Ident («namespace».Short (implode (lit "v2")))],
          App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]]))

/- HOL4: hol_baseProg_env_51 = write «int_bitwise_bits_of_int» int_bitwise_bits_of_int_v hol_baseProg_env_50 -/
def hol_baseProg_env_51 : sem_env v :=
  write (implode (lit "int_bitwise_bits_of_int")) int_bitwise_bits_of_int_v hol_baseProg_env_50

/- HOL4: int_bitwise_num_of_bits_v =
  Recclosure (merge_env hol_baseProg_env_51 init_env)
    [(«int_bitwise_num_of_bits»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          If (Var (Short «v2»))
            (App (Arith Add IntT)
               [Lit (IntLit 1);
                App (Arith Mul IntT)
                  [Lit (IntLit 2); App Opapp [Var (Short «int_bitwise_num_of_bits»); Var (Short «v1»)]]])
            (App (Arith Mul IntT) [Lit (IntLit 2); App Opapp [Var (Short «int_bitwise_num_of_bits»); Var (Short «v1»)]]))])]
    «int_bitwise_num_of_bits» -/
def int_bitwise_num_of_bits_v : v :=
  Recclosure (merge_env hol_baseProg_env_51 init_env)
    [(implode (lit "int_bitwise_num_of_bits"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              If (Ident («namespace».Short (implode (lit "v2"))))
                (App (Arith ast.Add IntT)
                  [Lit (IntLit (int_of_num 1)),
                    App (Arith ast.Mul IntT)
                      [Lit (IntLit (int_of_num 2)),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "int_bitwise_num_of_bits"))),
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (App (Arith ast.Mul IntT)
                  [Lit (IntLit (int_of_num 2)),
                    App Opapp
                      [Ident («namespace».Short (implode (lit "int_bitwise_num_of_bits"))),
                        Ident («namespace».Short (implode (lit "v1")))]]))])]
    (implode (lit "int_bitwise_num_of_bits"))

/- HOL4: hol_baseProg_env_52 = write «int_bitwise_num_of_bits» int_bitwise_num_of_bits_v hol_baseProg_env_51 -/
def hol_baseProg_env_52 : sem_env v :=
  write (implode (lit "int_bitwise_num_of_bits")) int_bitwise_num_of_bits_v hol_baseProg_env_51

/- HOL4: int_bitwise_int_of_bits_v =
  Closure (merge_env hol_baseProg_env_52 init_env) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon NONE [Pvar «v3»; Pvar «v2»],
         If (Var (Short «v2»))
           (App Opapp
              [Var (Short «int_bitwise_int_not»);
               App Opapp
                 [Var (Short «int_bitwise_num_of_bits»);
                  App Opapp
                    [App Opapp [Var (Long «List» (Short «map»)); Fun «v1» (App (Arith Not BoolT) [Var (Short «v1»)])];
                     Var (Short «v3»)]]]) (App Opapp [Var (Short «int_bitwise_num_of_bits»); Var (Short «v3»)]))]) -/
def int_bitwise_int_of_bits_v : v :=
  Closure (merge_env hol_baseProg_env_52 init_env) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          If (Ident («namespace».Short (implode (lit "v2"))))
            (App Opapp
              [Ident («namespace».Short (implode (lit "int_bitwise_int_not"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "int_bitwise_num_of_bits"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v1"))
                              (App (Arith ast.Not BoolT) [Ident («namespace».Short (implode (lit "v1")))])],
                        Ident («namespace».Short (implode (lit "v3")))]]])
            (App Opapp
              [Ident («namespace».Short (implode (lit "int_bitwise_num_of_bits"))),
                Ident («namespace».Short (implode (lit "v3")))]))])

/- HOL4: hol_baseProg_env_53 = write «int_bitwise_int_of_bits» int_bitwise_int_of_bits_v hol_baseProg_env_52 -/
def hol_baseProg_env_53 : sem_env v :=
  write (implode (lit "int_bitwise_int_of_bits")) int_bitwise_int_of_bits_v hol_baseProg_env_52

/- HOL4: int_bitwise_bits_bitwise_v =
  Recclosure (merge_env hol_baseProg_env_53 init_env)
    [(«int_bitwise_bits_bitwise»,«v24»,
      Fun «v25»
        (Fun «v26»
           (Mat (Var (Short «v26»))
              [(Pcon NONE [Pvar «v23»; Pvar «v22»],
                Mat (Var (Short «v25»))
                  [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                    Mat (Con NONE [Var (Short «v21»); Var (Short «v20»)])
                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                        Mat (Con NONE [Var (Short «v23»); Var (Short «v22»)])
                          [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                            Mat (Var (Short «v17»))
                              [(Pcon (SOME (Short «[]»)) [],
                                Mat (Var (Short «v19»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    Con NONE
                                      [Con (SOME (Short «[]»)) [];
                                       App Opapp [App Opapp [Var (Short «v24»); Var (Short «v18»)]; Var (Short «v16»)]]);
                                   (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                                    Let (SOME «v3»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «int_bitwise_bits_bitwise»); Var (Short «v24»)];
                                             Con NONE [Var (Short «v4»); Var (Short «v18»)]];
                                          Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v16»)]])
                                      (Mat (Var (Short «v3»))
                                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                           Con NONE
                                             [Con (SOME (Short «::»))
                                                [App Opapp
                                                   [App Opapp [Var (Short «v24»); Var (Short «v5»)]; Var (Short «v16»)];
                                                 Var (Short «v2»)]; Var (Short «v1»)])]))]);
                               (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
                                Mat (Var (Short «v19»))
                                  [(Pcon (SOME (Short «[]»)) [],
                                    Let (SOME «v8»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «int_bitwise_bits_bitwise»); Var (Short «v24»)];
                                             Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v18»)]];
                                          Con NONE [Var (Short «v14»); Var (Short «v16»)]])
                                      (Mat (Var (Short «v8»))
                                         [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                           Con NONE
                                             [Con (SOME (Short «::»))
                                                [App Opapp
                                                   [App Opapp [Var (Short «v24»); Var (Short «v18»)]; Var (Short «v15»)];
                                                 Var (Short «v7»)]; Var (Short «v6»)])]));
                                   (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
                                    Let (SOME «v11»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «int_bitwise_bits_bitwise»); Var (Short «v24»)];
                                             Con NONE [Var (Short «v12»); Var (Short «v18»)]];
                                          Con NONE [Var (Short «v14»); Var (Short «v16»)]])
                                      (Mat (Var (Short «v11»))
                                         [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                                           Con NONE
                                             [Con (SOME (Short «::»))
                                                [App Opapp
                                                   [App Opapp [Var (Short «v24»); Var (Short «v13»)]; Var (Short «v15»)];
                                                 Var (Short «v10»)]; Var (Short «v9»)])]))])])])])])])))]
    «int_bitwise_bits_bitwise» -/
def int_bitwise_bits_bitwise_v : v :=
  Recclosure (merge_env hol_baseProg_env_53 init_env)
    [(implode (lit "int_bitwise_bits_bitwise"), implode (lit "v24"),
        Fun (implode (lit "v25"))
          (Fun (implode (lit "v26"))
            (Mat (Ident («namespace».Short (implode (lit "v26"))))
              [(Pcon none [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                  Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                        Mat
                          (Con none
                            [Ident («namespace».Short (implode (lit "v21"))),
                              Ident («namespace».Short (implode (lit "v20")))])
                          [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              Mat
                                (Con none
                                  [Ident («namespace».Short (implode (lit "v23"))),
                                    Ident («namespace».Short (implode (lit "v22")))])
                                [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                    Mat (Ident («namespace».Short (implode (lit "v17"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat (Ident («namespace».Short (implode (lit "v19"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con none
                                                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                    App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "v24"))),
                                                            Ident («namespace».Short (implode (lit "v18")))],
                                                        Ident («namespace».Short (implode (lit "v16")))]]),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                                Let (some (implode (lit "v3")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "int_bitwise_bits_bitwise"))),
                                                              Ident («namespace».Short (implode (lit "v24")))],
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v4"))),
                                                              Ident («namespace».Short (implode (lit "v18")))]],
                                                      Con none
                                                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                          Ident («namespace».Short (implode (lit "v16")))]])
                                                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "v24"))),
                                                                        Ident («namespace».Short (implode (lit "v5")))],
                                                                    Ident («namespace».Short (implode (lit "v16")))],
                                                                Ident («namespace».Short (implode (lit "v2")))],
                                                            Ident («namespace».Short (implode (lit "v1")))])]))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                                          Mat (Ident («namespace».Short (implode (lit "v19"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Let (some (implode (lit "v8")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "int_bitwise_bits_bitwise"))),
                                                              Ident («namespace».Short (implode (lit "v24")))],
                                                          Con none
                                                            [Con (some («namespace».Short (implode (lit "[]")))) [],
                                                              Ident («namespace».Short (implode (lit "v18")))]],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v14"))),
                                                          Ident («namespace».Short (implode (lit "v16")))]])
                                                  (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                                    [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "v24"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v18")))],
                                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                                Ident («namespace».Short (implode (lit "v7")))],
                                                            Ident («namespace».Short (implode (lit "v6")))])])),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                                                Let (some (implode (lit "v11")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "int_bitwise_bits_bitwise"))),
                                                              Ident («namespace».Short (implode (lit "v24")))],
                                                          Con none
                                                            [Ident («namespace».Short (implode (lit "v12"))),
                                                              Ident («namespace».Short (implode (lit "v18")))]],
                                                      Con none
                                                        [Ident («namespace».Short (implode (lit "v14"))),
                                                          Ident («namespace».Short (implode (lit "v16")))]])
                                                  (Mat (Ident («namespace».Short (implode (lit "v11"))))
                                                    [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                                                        Con none
                                                          [Con (some («namespace».Short (implode (lit "::"))))
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [Ident («namespace».Short (implode (lit "v24"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v13")))],
                                                                    Ident («namespace».Short (implode (lit "v15")))],
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            Ident
                                                              («namespace».Short
                                                                (implode (lit "v9")))])]))])])])])])])))]
    (implode (lit "int_bitwise_bits_bitwise"))

/- HOL4: hol_baseProg_env_54 = write «int_bitwise_bits_bitwise» int_bitwise_bits_bitwise_v hol_baseProg_env_53 -/
def hol_baseProg_env_54 : sem_env v :=
  write (implode (lit "int_bitwise_bits_bitwise")) int_bitwise_bits_bitwise_v hol_baseProg_env_53

/- HOL4: int_bitwise_int_bitwise_v =
  Closure (merge_env hol_baseProg_env_54 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [Var (Short «int_bitwise_int_of_bits»);
              App Opapp
                [App Opapp
                   [App Opapp [Var (Short «int_bitwise_bits_bitwise»); Var (Short «v1»)];
                    App Opapp [Var (Short «int_bitwise_bits_of_int»); Var (Short «v2»)]];
                 App Opapp [Var (Short «int_bitwise_bits_of_int»); Var (Short «v3»)]]]))) -/
def int_bitwise_int_bitwise_v : v :=
  Closure (merge_env hol_baseProg_env_54 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [Ident («namespace».Short (implode (lit "int_bitwise_int_of_bits"))),
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "int_bitwise_bits_bitwise"))),
                        Ident («namespace».Short (implode (lit "v1")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "int_bitwise_bits_of_int"))),
                        Ident («namespace».Short (implode (lit "v2")))]],
                App Opapp
                  [Ident («namespace».Short (implode (lit "int_bitwise_bits_of_int"))),
                    Ident («namespace».Short (implode (lit "v3")))]]])))

/- HOL4: hol_baseProg_env_55 = write «int_bitwise_int_bitwise» int_bitwise_int_bitwise_v hol_baseProg_env_54 -/
def hol_baseProg_env_55 : sem_env v :=
  write (implode (lit "int_bitwise_int_bitwise")) int_bitwise_int_bitwise_v hol_baseProg_env_54

/- HOL4: int_bitwise_int_and_v =
  Closure (merge_env hol_baseProg_env_55 init_env) «v3»
    (Fun «v4»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «int_bitwise_int_bitwise»);
                 Fun «v2» (Fun «v1» (Log Andalso (Var (Short «v2»)) (Var (Short «v1»))))]; Var (Short «v3»)];
           Var (Short «v4»)])) -/
def int_bitwise_int_and_v : v :=
  Closure (merge_env hol_baseProg_env_55 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "int_bitwise_int_bitwise"))),
                  Fun (implode (lit "v2"))
                    (Fun (implode (lit "v1"))
                      (Log Andalso (Ident («namespace».Short (implode (lit "v2"))))
                        (Ident («namespace».Short (implode (lit "v1"))))))],
              Ident («namespace».Short (implode (lit "v3")))],
          Ident («namespace».Short (implode (lit "v4")))]))

/- HOL4: hol_baseProg_env_56 = write «int_bitwise_int_and» int_bitwise_int_and_v hol_baseProg_env_55 -/
def hol_baseProg_env_56 : sem_env v :=
  write (implode (lit "int_bitwise_int_and")) int_bitwise_int_and_v hol_baseProg_env_55

/- HOL4: int_bitwise_int_or_v =
  Closure (merge_env hol_baseProg_env_56 init_env) «v3»
    (Fun «v4»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «int_bitwise_int_bitwise»);
                 Fun «v2» (Fun «v1» (Log Orelse (Var (Short «v2»)) (Var (Short «v1»))))]; Var (Short «v3»)];
           Var (Short «v4»)])) -/
def int_bitwise_int_or_v : v :=
  Closure (merge_env hol_baseProg_env_56 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "int_bitwise_int_bitwise"))),
                  Fun (implode (lit "v2"))
                    (Fun (implode (lit "v1"))
                      (Log Orelse (Ident («namespace».Short (implode (lit "v2"))))
                        (Ident («namespace».Short (implode (lit "v1"))))))],
              Ident («namespace».Short (implode (lit "v3")))],
          Ident («namespace».Short (implode (lit "v4")))]))

/- HOL4: hol_baseProg_env_57 = write «int_bitwise_int_or» int_bitwise_int_or_v hol_baseProg_env_56 -/
def hol_baseProg_env_57 : sem_env v :=
  write (implode (lit "int_bitwise_int_or")) int_bitwise_int_or_v hol_baseProg_env_56

/- HOL4: int_bitwise_int_xor_v =
  Closure (merge_env hol_baseProg_env_57 init_env) «v3»
    (Fun «v4»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Short «int_bitwise_int_bitwise»);
                 Fun «v2»
                   (Fun «v1» (App (Arith Not BoolT) [App (Test Equal BoolT) [Var (Short «v2»); Var (Short «v1»)]]))];
              Var (Short «v3»)]; Var (Short «v4»)])) -/
def int_bitwise_int_xor_v : v :=
  Closure (merge_env hol_baseProg_env_57 init_env) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "int_bitwise_int_bitwise"))),
                  Fun (implode (lit "v2"))
                    (Fun (implode (lit "v1"))
                      (App (Arith ast.Not BoolT)
                        [App (Test ast.Equal BoolT)
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]]))],
              Ident («namespace».Short (implode (lit "v3")))],
          Ident («namespace».Short (implode (lit "v4")))]))

/- HOL4: hol_baseProg_env_58 = write «int_bitwise_int_xor» int_bitwise_int_xor_v hol_baseProg_env_57 -/
def hol_baseProg_env_58 : sem_env v :=
  write (implode (lit "int_bitwise_int_xor")) int_bitwise_int_xor_v hol_baseProg_env_57

/- HOL4: integer_word_w2i_v =
  Closure (merge_env hol_baseProg_env_58 init_env) «v1»
    (If
       (App (Test (Compare Lt) IntT)
          [App (FromTo (WordT W64) IntT) [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)]];
           Lit (IntLit 2147483648)])
       (App (FromTo (WordT W64) IntT) [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)]])
       (App (Arith Sub IntT)
          [App (FromTo (WordT W64) IntT) [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v1»); Lit (Word64 32w)]];
           Lit (IntLit 4294967296)])) -/
def integer_word_w2i_v : v :=
  Closure (merge_env hol_baseProg_env_58 init_env) (implode (lit "v1"))
    (If
      (App (Test (Compare Lt) IntT)
        [App (FromTo (WordT W64) IntT)
            [App (Arith (Shift Lsr) (WordT W64))
                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 32))]],
          Lit (IntLit (int_of_num 2147483648))])
      (App (FromTo (WordT W64) IntT)
        [App (Arith (Shift Lsr) (WordT W64)) [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 32))]])
      (App (Arith ast.Sub IntT)
        [App (FromTo (WordT W64) IntT)
            [App (Arith (Shift Lsr) (WordT W64))
                [Ident («namespace».Short (implode (lit "v1"))), Lit (Word64 (n2w 32))]],
          Lit (IntLit (int_of_num 4294967296))]))

/- HOL4: hol_baseProg_env_59 = write «integer_word_w2i» integer_word_w2i_v hol_baseProg_env_58 -/
def hol_baseProg_env_59 : sem_env v :=
  write (implode (lit "integer_word_w2i")) integer_word_w2i_v hol_baseProg_env_58

/- HOL4: multiword_n2mw_v =
  Recclosure (merge_env hol_baseProg_env_59 init_env)
    [(«multiword_n2mw»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
        (Con (SOME (Short «::»))
           [App (Arith (Shift Lsl) (WordT W64))
              [App (FromTo IntT (WordT W64))
                 [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 4294967296)]]; Lit (Word64 32w)];
            App Opapp
              [Var (Short «multiword_n2mw»);
               App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 4294967296)]]]))] «multiword_n2mw» -/
def multiword_n2mw_v : v :=
  Recclosure (merge_env hol_baseProg_env_59 init_env)
    [(implode (lit "multiword_n2mw"), implode (lit "v1"),
        If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
          (Con (some («namespace».Short (implode (lit "[]")))) [])
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (Arith (Shift Lsl) (WordT W64))
                [App (FromTo IntT (WordT W64))
                    [App (Arith (ast.Mod RoundDown) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4294967296))]],
                  Lit (Word64 (n2w 32))],
              App Opapp
                [Ident («namespace».Short (implode (lit "multiword_n2mw"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 4294967296))]]]))]
    (implode (lit "multiword_n2mw"))

/- HOL4: hol_baseProg_env_60 = write «multiword_n2mw» multiword_n2mw_v hol_baseProg_env_59 -/
def hol_baseProg_env_60 : sem_env v :=
  write (implode (lit "multiword_n2mw")) multiword_n2mw_v hol_baseProg_env_59

/- HOL4: multiword_i2mw_v =
  Closure (merge_env hol_baseProg_env_60 init_env) «v1»
    (Con NONE
       [App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 0)];
        App Opapp
          [Var (Short «multiword_n2mw»);
           Let (SOME «k») (Var (Short «v1»))
             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))]]) -/
def multiword_i2mw_v : v :=
  Closure (merge_env hol_baseProg_env_60 init_env) (implode (lit "v1"))
    (Con none
      [App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))],
        App Opapp
          [Ident («namespace».Short (implode (lit "multiword_n2mw"))),
            Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v1"))))
              (If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                (App (Arith ast.Sub IntT) [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                (Ident («namespace».Short (implode (lit "k")))))]])

/- HOL4: hol_baseProg_env_61 = write «multiword_i2mw» multiword_i2mw_v hol_baseProg_env_60 -/
def hol_baseProg_env_61 : sem_env v :=
  write (implode (lit "multiword_i2mw")) multiword_i2mw_v hol_baseProg_env_60

/- HOL4: byte_byte_index_v =
  Closure (merge_env hol_baseProg_env_61 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1») (Lit (IntLit 4))
          (If (Var (Short «v3»))
             (App (Arith Mul IntT)
                [Lit (IntLit 8);
                 Let (SOME «k»)
                   (App (Arith Sub IntT)
                      [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)));
                       App (Arith (Mod RoundDown) IntT)
                         [App (FromTo (WordT W64) IntT)
                            [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 32w)]];
                          Var (Short «v1»)]])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))])
             (App (Arith Mul IntT)
                [Lit (IntLit 8);
                 App (Arith (Mod RoundDown) IntT)
                   [App (FromTo (WordT W64) IntT)
                      [App (Arith (Shift Lsr) (WordT W64)) [Var (Short «v2»); Lit (Word64 32w)]]; Var (Short «v1»)]])))) -/
def byte_byte_index_v : v :=
  Closure (merge_env hol_baseProg_env_61 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Let (some (implode (lit "v1"))) (Lit (IntLit (int_of_num 4)))
        (If (Ident («namespace».Short (implode (lit "v3"))))
          (App (Arith ast.Mul IntT)
            [Lit (IntLit (int_of_num 8)),
              Let (some (implode (lit "k")))
                (App (Arith ast.Sub IntT)
                  [Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                    App (Arith (ast.Mod RoundDown) IntT)
                      [App (FromTo (WordT W64) IntT)
                          [App (Arith (Shift Lsr) (WordT W64))
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 32))]],
                        Ident («namespace».Short (implode (lit "v1")))]])
                (If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
          (App (Arith ast.Mul IntT)
            [Lit (IntLit (int_of_num 8)),
              App (Arith (ast.Mod RoundDown) IntT)
                [App (FromTo (WordT W64) IntT)
                    [App (Arith (Shift Lsr) (WordT W64))
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (Word64 (n2w 32))]],
                  Ident («namespace».Short (implode (lit "v1")))]]))))

/- HOL4: hol_baseProg_env_62 = write «byte_byte_index» byte_byte_index_v hol_baseProg_env_61 -/
def hol_baseProg_env_62 : sem_env v :=
  write (implode (lit "byte_byte_index")) byte_byte_index_v hol_baseProg_env_61

/- HOL4: byte_set_byte_v =
  Closure (merge_env hol_baseProg_env_62 init_env) «v2»
    (Fun «v3»
       (Fun «v5»
          (Fun «v4»
             (Let (SOME «v1»)
                (App Opapp [App Opapp [Var (Short «byte_byte_index»); Var (Short «v2»)]; Var (Short «v4»)])
                (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                   (App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                             Lit (Word64 0w)]; Lit (Word64 32w)];
                       App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFF0000000000w)]])
                   (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 8)])
                      (App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                                   Lit (Word64 0w)]; Lit (Word64 32w)]; Lit (Word64 8w)];
                          App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFF00FF00000000w)]])
                      (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 16)])
                         (App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                                      Lit (Word64 0w)]; Lit (Word64 32w)]; Lit (Word64 16w)];
                             App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFF00FFFF00000000w)]])
                         (App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                                      Lit (Word64 0w)]; Lit (Word64 32w)]; Lit (Word64 24w)];
                             App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFF00000000w)]])))))))) -/
def byte_set_byte_v : v :=
  Closure (merge_env hol_baseProg_env_62 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Let (some (implode (lit "v1")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "byte_byte_index"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v4")))])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
              (App (Arith ast.Or (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                    [App (Arith (Shift Lsr) (WordT W64))
                        [App (FromTo IntT (WordT W64))
                            [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                          Lit (Word64 (n2w 0))],
                      Lit (Word64 (n2w 32))],
                  App (Arith ast.And (WordT W64))
                    [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18446742974197923840))]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8))])
                (App (Arith ast.Or (WordT W64))
                  [App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                          [App (Arith (Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                                Lit (Word64 (n2w 0))],
                            Lit (Word64 (n2w 32))],
                        Lit (Word64 (n2w 8))],
                    App (Arith ast.And (WordT W64))
                      [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18446463693949501440))]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                  (App (Arith ast.Or (WordT W64))
                    [App (Arith (Shift Lsl) (WordT W64))
                        [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                                  Lit (Word64 (n2w 0))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 16))],
                      App (Arith ast.And (WordT W64))
                        [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18374967950353367040))]])
                  (App (Arith ast.Or (WordT W64))
                    [App (Arith (Shift Lsl) (WordT W64))
                        [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                                  Lit (Word64 (n2w 0))],
                              Lit (Word64 (n2w 32))],
                          Lit (Word64 (n2w 24))],
                      App (Arith ast.And (WordT W64))
                        [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 72057589742960640))]]))))))))

/- HOL4: hol_baseProg_env_63 = write «byte_set_byte» byte_set_byte_v hol_baseProg_env_62 -/
def hol_baseProg_env_63 : sem_env v :=
  write (implode (lit "byte_set_byte")) byte_set_byte_v hol_baseProg_env_62

/- HOL4: byte_bytes_to_word_v =
  Recclosure (merge_env hol_baseProg_env_63 init_env)
    [(«byte_bytes_to_word»,«v6»,
      Fun «v3»
        (Fun «v5»
           (Fun «v7»
              (Fun «v4»
                 (If (App (Test Equal IntT) [Var (Short «v6»); Lit (IntLit 0)]) (Var (Short «v7»))
                    (Mat (Var (Short «v5»))
                       [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
                        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                         App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «byte_set_byte»); Var (Short «v3»)]; Var (Short «v2»)];
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «byte_bytes_to_word»);
                                              Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v6»); Lit (IntLit 1)])
                                                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                   (Lit (IntLit 0)) (Var (Short «k»)))];
                                           App (Arith Add (WordT W64)) [Var (Short «v3»); Lit (Word64 0x100000000w)]];
                                        Var (Short «v1»)]; Var (Short «v7»)]; Var (Short «v4»)]]; Var (Short «v4»)])]))))))]
    «byte_bytes_to_word» -/
def byte_bytes_to_word_v : v :=
  Recclosure (merge_env hol_baseProg_env_63 init_env)
    [(implode (lit "byte_bytes_to_word"), implode (lit "v6"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v4"))
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 0))])
                  (Ident («namespace».Short (implode (lit "v7"))))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v7")))),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "byte_set_byte"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "byte_bytes_to_word"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                App (Arith ast.Add (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3"))),
                                                    Lit (Word64 (n2w 4294967296))]],
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Ident («namespace».Short (implode (lit "v4")))]],
                            Ident («namespace».Short (implode (lit "v4")))])]))))))]
    (implode (lit "byte_bytes_to_word"))

/- HOL4: hol_baseProg_env_64 = write «byte_bytes_to_word» byte_bytes_to_word_v hol_baseProg_env_63 -/
def hol_baseProg_env_64 : sem_env v :=
  write (implode (lit "byte_bytes_to_word")) byte_bytes_to_word_v hol_baseProg_env_63

/- HOL4: integer_word_w2i_1_v =
  Closure (merge_env hol_baseProg_env_64 init_env) «v1»
    (If
       (App (Test (Compare Lt) IntT)
          [App (FromTo (WordT W64) IntT) [Var (Short «v1»)]; Lit (IntLit 9223372036854775808)])
       (App (FromTo (WordT W64) IntT) [Var (Short «v1»)])
       (App (Arith Sub IntT) [App (FromTo (WordT W64) IntT) [Var (Short «v1»)]; Lit (IntLit 18446744073709551616)])) -/
def integer_word_w2i_1_v : v :=
  Closure (merge_env hol_baseProg_env_64 init_env) (implode (lit "v1"))
    (If
      (App (Test (Compare Lt) IntT)
        [App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v1")))],
          Lit (IntLit (int_of_num 9223372036854775808))])
      (App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v1")))])
      (App (Arith ast.Sub IntT)
        [App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v1")))],
          Lit (IntLit (int_of_num 18446744073709551616))]))

/- HOL4: hol_baseProg_env_65 = write «integer_word_w2i_1» integer_word_w2i_1_v hol_baseProg_env_64 -/
def hol_baseProg_env_65 : sem_env v :=
  write (implode (lit "integer_word_w2i_1")) integer_word_w2i_1_v hol_baseProg_env_64

/- HOL4: multiword_n2mw_1_v =
  Recclosure (merge_env hol_baseProg_env_65 init_env)
    [(«multiword_n2mw_1»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
        (Con (SOME (Short «::»))
           [App (FromTo IntT (WordT W64))
              [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 18446744073709551616)]];
            App Opapp
              [Var (Short «multiword_n2mw_1»);
               App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 18446744073709551616)]]]))]
    «multiword_n2mw_1» -/
def multiword_n2mw_1_v : v :=
  Recclosure (merge_env hol_baseProg_env_65 init_env)
    [(implode (lit "multiword_n2mw_1"), implode (lit "v1"),
        If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
          (Con (some («namespace».Short (implode (lit "[]")))) [])
          (Con (some («namespace».Short (implode (lit "::"))))
            [App (FromTo IntT (WordT W64))
                [App (Arith (ast.Mod RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 18446744073709551616))]],
              App Opapp
                [Ident («namespace».Short (implode (lit "multiword_n2mw_1"))),
                  App (Arith (ast.Div RoundDown) IntT)
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Lit (IntLit (int_of_num 18446744073709551616))]]]))]
    (implode (lit "multiword_n2mw_1"))

/- HOL4: hol_baseProg_env_66 = write «multiword_n2mw_1» multiword_n2mw_1_v hol_baseProg_env_65 -/
def hol_baseProg_env_66 : sem_env v :=
  write (implode (lit "multiword_n2mw_1")) multiword_n2mw_1_v hol_baseProg_env_65

/- HOL4: multiword_i2mw_1_v =
  Closure (merge_env hol_baseProg_env_66 init_env) «v1»
    (Con NONE
       [App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 0)];
        App Opapp
          [Var (Short «multiword_n2mw_1»);
           Let (SOME «k») (Var (Short «v1»))
             (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                (App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «k»)]) (Var (Short «k»)))]]) -/
def multiword_i2mw_1_v : v :=
  Closure (merge_env hol_baseProg_env_66 init_env) (implode (lit "v1"))
    (Con none
      [App (Test (Compare Lt) IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))],
        App Opapp
          [Ident («namespace».Short (implode (lit "multiword_n2mw_1"))),
            Let (some (implode (lit "k"))) (Ident («namespace».Short (implode (lit "v1"))))
              (If
                (App (Test (Compare Lt) IntT)
                  [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                (App (Arith ast.Sub IntT) [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "k")))])
                (Ident («namespace».Short (implode (lit "k")))))]])

/- HOL4: hol_baseProg_env_67 = write «multiword_i2mw_1» multiword_i2mw_1_v hol_baseProg_env_66 -/
def hol_baseProg_env_67 : sem_env v :=
  write (implode (lit "multiword_i2mw_1")) multiword_i2mw_1_v hol_baseProg_env_66

/- HOL4: byte_byte_index_1_v =
  Closure (merge_env hol_baseProg_env_67 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1») (Lit (IntLit 8))
          (If (Var (Short «v3»))
             (App (Arith Mul IntT)
                [Lit (IntLit 8);
                 Let (SOME «k»)
                   (App (Arith Sub IntT)
                      [Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)])
                         (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                            (Var (Short «k»)));
                       App (Arith (Mod RoundDown) IntT)
                         [App (FromTo (WordT W64) IntT) [Var (Short «v2»)]; Var (Short «v1»)]])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))])
             (App (Arith Mul IntT)
                [Lit (IntLit 8);
                 App (Arith (Mod RoundDown) IntT) [App (FromTo (WordT W64) IntT) [Var (Short «v2»)]; Var (Short «v1»)]])))) -/
def byte_byte_index_1_v : v :=
  Closure (merge_env hol_baseProg_env_67 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Let (some (implode (lit "v1"))) (Lit (IntLit (int_of_num 8)))
        (If (Ident («namespace».Short (implode (lit "v3"))))
          (App (Arith ast.Mul IntT)
            [Lit (IntLit (int_of_num 8)),
              Let (some (implode (lit "k")))
                (App (Arith ast.Sub IntT)
                  [Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                    App (Arith (ast.Mod RoundDown) IntT)
                      [App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v1")))]])
                (If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))])
          (App (Arith ast.Mul IntT)
            [Lit (IntLit (int_of_num 8)),
              App (Arith (ast.Mod RoundDown) IntT)
                [App (FromTo (WordT W64) IntT) [Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))]]))))

/- HOL4: hol_baseProg_env_68 = write «byte_byte_index_1» byte_byte_index_1_v hol_baseProg_env_67 -/
def hol_baseProg_env_68 : sem_env v :=
  write (implode (lit "byte_byte_index_1")) byte_byte_index_1_v hol_baseProg_env_67

/- HOL4: byte_set_byte_1_v =
  Closure (merge_env hol_baseProg_env_68 init_env) «v2»
    (Fun «v3»
       (Fun «v5»
          (Fun «v4»
             (Let (SOME «v1»)
                (App Opapp [App Opapp [Var (Short «byte_byte_index_1»); Var (Short «v2»)]; Var (Short «v4»)])
                (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)])
                   (App (Arith Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                         [App (Arith (Shift Lsr) (WordT W64))
                            [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                             Lit (Word64 0w)]; Lit (Word64 0w)];
                       App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFFFFFFFFFF00w)]])
                   (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 8)])
                      (App (Arith Or (WordT W64))
                         [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                                   Lit (Word64 0w)]; Lit (Word64 0w)]; Lit (Word64 8w)];
                          App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFFFFFFFF00FFw)]])
                      (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 16)])
                         (App (Arith Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                     [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                                      Lit (Word64 0w)]; Lit (Word64 0w)]; Lit (Word64 16w)];
                             App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFFFFFF00FFFFw)]])
                         (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 24)])
                            (App (Arith Or (WordT W64))
                               [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64)) [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]];
                                         Lit (Word64 0w)]; Lit (Word64 0w)]; Lit (Word64 24w)];
                                App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFFFF00FFFFFFw)]])
                            (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 32)])
                               (App (Arith Or (WordT W64))
                                  [App (Arith (Shift Lsl) (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsr) (WordT W64))
                                           [App (FromTo IntT (WordT W64))
                                              [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]]; Lit (Word64 0w)];
                                         Lit (Word64 0w)]; Lit (Word64 32w)];
                                   App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFF00FFFFFFFFw)]])
                               (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 40)])
                                  (App (Arith Or (WordT W64))
                                     [App (Arith (Shift Lsl) (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsr) (WordT W64))
                                              [App (FromTo IntT (WordT W64))
                                                 [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]]; Lit (Word64 0w)];
                                            Lit (Word64 0w)]; Lit (Word64 40w)];
                                      App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFF00FFFFFFFFFFw)]])
                                  (If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 48)])
                                     (App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]]; Lit (Word64 0w)];
                                               Lit (Word64 0w)]; Lit (Word64 48w)];
                                         App (Arith And (WordT W64))
                                           [Var (Short «v5»); Lit (Word64 0xFF00FFFFFFFFFFFFw)]])
                                     (App (Arith Or (WordT W64))
                                        [App (Arith (Shift Lsl) (WordT W64))
                                           [App (Arith (Shift Lsl) (WordT W64))
                                              [App (Arith (Shift Lsr) (WordT W64))
                                                 [App (FromTo IntT (WordT W64))
                                                    [App (FromTo (WordT W8) IntT) [Var (Short «v3»)]]; Lit (Word64 0w)];
                                               Lit (Word64 0w)]; Lit (Word64 56w)];
                                         App (Arith And (WordT W64)) [Var (Short «v5»); Lit (Word64 0xFFFFFFFFFFFFFFw)]])))))))))))) -/
def byte_set_byte_1_v : v :=
  Closure (merge_env hol_baseProg_env_68 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v4"))
          (Let (some (implode (lit "v1")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "byte_byte_index_1"))),
                    Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v4")))])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 0))])
              (App (Arith ast.Or (WordT W64))
                [App (Arith (Shift Lsl) (WordT W64))
                    [App (Arith (Shift Lsr) (WordT W64))
                        [App (FromTo IntT (WordT W64))
                            [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                          Lit (Word64 (n2w 0))],
                      Lit (Word64 (n2w 0))],
                  App (Arith ast.And (WordT W64))
                    [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18446744073709551360))]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 8))])
                (App (Arith ast.Or (WordT W64))
                  [App (Arith (Shift Lsl) (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                          [App (Arith (Shift Lsr) (WordT W64))
                              [App (FromTo IntT (WordT W64))
                                  [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                                Lit (Word64 (n2w 0))],
                            Lit (Word64 (n2w 0))],
                        Lit (Word64 (n2w 8))],
                    App (Arith ast.And (WordT W64))
                      [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18446744073709486335))]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 16))])
                  (App (Arith ast.Or (WordT W64))
                    [App (Arith (Shift Lsl) (WordT W64))
                        [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsr) (WordT W64))
                                [App (FromTo IntT (WordT W64))
                                    [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                                  Lit (Word64 (n2w 0))],
                              Lit (Word64 (n2w 0))],
                          Lit (Word64 (n2w 16))],
                      App (Arith ast.And (WordT W64))
                        [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18446744073692839935))]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 24))])
                    (App (Arith ast.Or (WordT W64))
                      [App (Arith (Shift Lsl) (WordT W64))
                          [App (Arith (Shift Lsl) (WordT W64))
                              [App (Arith (Shift Lsr) (WordT W64))
                                  [App (FromTo IntT (WordT W64))
                                      [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                                    Lit (Word64 (n2w 0))],
                                Lit (Word64 (n2w 0))],
                            Lit (Word64 (n2w 24))],
                        App (Arith ast.And (WordT W64))
                          [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18446744069431361535))]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 32))])
                      (App (Arith ast.Or (WordT W64))
                        [App (Arith (Shift Lsl) (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsr) (WordT W64))
                                    [App (FromTo IntT (WordT W64))
                                        [App (FromTo (WordT W8) IntT) [Ident («namespace».Short (implode (lit "v3")))]],
                                      Lit (Word64 (n2w 0))],
                                  Lit (Word64 (n2w 0))],
                              Lit (Word64 (n2w 32))],
                          App (Arith ast.And (WordT W64))
                            [Ident («namespace».Short (implode (lit "v5"))), Lit (Word64 (n2w 18446742978492891135))]])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 40))])
                        (App (Arith ast.Or (WordT W64))
                          [App (Arith (Shift Lsl) (WordT W64))
                              [App (Arith (Shift Lsl) (WordT W64))
                                  [App (Arith (Shift Lsr) (WordT W64))
                                      [App (FromTo IntT (WordT W64))
                                          [App (FromTo (WordT W8) IntT)
                                              [Ident («namespace».Short (implode (lit "v3")))]],
                                        Lit (Word64 (n2w 0))],
                                    Lit (Word64 (n2w 0))],
                                Lit (Word64 (n2w 40))],
                            App (Arith ast.And (WordT W64))
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Lit (Word64 (n2w 18446463698244468735))]])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 48))])
                          (App (Arith ast.Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (FromTo (WordT W8) IntT)
                                                [Ident («namespace».Short (implode (lit "v3")))]],
                                          Lit (Word64 (n2w 0))],
                                      Lit (Word64 (n2w 0))],
                                  Lit (Word64 (n2w 48))],
                              App (Arith ast.And (WordT W64))
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Lit (Word64 (n2w 18374967954648334335))]])
                          (App (Arith ast.Or (WordT W64))
                            [App (Arith (Shift Lsl) (WordT W64))
                                [App (Arith (Shift Lsl) (WordT W64))
                                    [App (Arith (Shift Lsr) (WordT W64))
                                        [App (FromTo IntT (WordT W64))
                                            [App (FromTo (WordT W8) IntT)
                                                [Ident («namespace».Short (implode (lit "v3")))]],
                                          Lit (Word64 (n2w 0))],
                                      Lit (Word64 (n2w 0))],
                                  Lit (Word64 (n2w 56))],
                              App (Arith ast.And (WordT W64))
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Lit (Word64 (n2w 72057594037927935))]]))))))))))))

/- HOL4: hol_baseProg_env_69 = write «byte_set_byte_1» byte_set_byte_1_v hol_baseProg_env_68 -/
def hol_baseProg_env_69 : sem_env v :=
  write (implode (lit "byte_set_byte_1")) byte_set_byte_1_v hol_baseProg_env_68

/- HOL4: byte_bytes_to_word_1_v =
  Recclosure (merge_env hol_baseProg_env_69 init_env)
    [(«byte_bytes_to_word_1»,«v6»,
      Fun «v3»
        (Fun «v5»
           (Fun «v7»
              (Fun «v4»
                 (If (App (Test Equal IntT) [Var (Short «v6»); Lit (IntLit 0)]) (Var (Short «v7»))
                    (Mat (Var (Short «v5»))
                       [(Pcon (SOME (Short «[]»)) [],Var (Short «v7»));
                        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                         App Opapp
                           [App Opapp
                              [App Opapp [App Opapp [Var (Short «byte_set_byte_1»); Var (Short «v3»)]; Var (Short «v2»)];
                               App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [Var (Short «byte_bytes_to_word_1»);
                                              Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v6»); Lit (IntLit 1)])
                                                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                   (Lit (IntLit 0)) (Var (Short «k»)))];
                                           App (Arith Add (WordT W64)) [Var (Short «v3»); Lit (Word64 1w)]];
                                        Var (Short «v1»)]; Var (Short «v7»)]; Var (Short «v4»)]]; Var (Short «v4»)])]))))))]
    «byte_bytes_to_word_1» -/
def byte_bytes_to_word_1_v : v :=
  Recclosure (merge_env hol_baseProg_env_69 init_env)
    [(implode (lit "byte_bytes_to_word_1"), implode (lit "v6"),
        Fun (implode (lit "v3"))
          (Fun (implode (lit "v5"))
            (Fun (implode (lit "v7"))
              (Fun (implode (lit "v4"))
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 0))])
                  (Ident («namespace».Short (implode (lit "v7"))))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v7")))),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "byte_set_byte_1"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "byte_bytes_to_word_1"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v6"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                App (Arith ast.Add (WordT W64))
                                                  [Ident («namespace».Short (implode (lit "v3"))),
                                                    Lit (Word64 (n2w 1))]],
                                            Ident («namespace».Short (implode (lit "v1")))],
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    Ident («namespace».Short (implode (lit "v4")))]],
                            Ident («namespace».Short (implode (lit "v4")))])]))))))]
    (implode (lit "byte_bytes_to_word_1"))

/- HOL4: hol_baseProg_env_70 = write «byte_bytes_to_word_1» byte_bytes_to_word_1_v hol_baseProg_env_69 -/
def hol_baseProg_env_70 : sem_env v :=
  write (implode (lit "byte_bytes_to_word_1")) byte_bytes_to_word_1_v hol_baseProg_env_69

/- HOL4: hol_baseProg_env_71 =
  write_cons «Posn» (2,TypeStamp «Posn» 51 2)
    (write_cons «Eofpt» (0,TypeStamp «Eofpt» 51 1)
       (write_cons «Unknownpt» (0,TypeStamp «Unknownpt» 51 0) hol_baseProg_env_70)) -/
def hol_baseProg_env_71 : sem_env v :=
  write_cons (implode (lit "Posn")) (2, TypeStamp (implode (lit "Posn")) 51 2)
    (write_cons (implode (lit "Eofpt")) (0, TypeStamp (implode (lit "Eofpt")) 51 1)
      (write_cons (implode (lit "Unknownpt")) (0, TypeStamp (implode (lit "Unknownpt")) 51 0) hol_baseProg_env_70))

/- HOL4: location_locnle_v =
  Closure (merge_env hol_baseProg_env_71 init_env) «v7»
    (Fun «v8»
       (Mat (Var (Short «v7»))
          [(Pcon (SOME (Short «Unknownpt»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
           (Pcon (SOME (Short «Eofpt»)) [],
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Unknownpt»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Eofpt»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Posn»)) [Pvar «v2»; Pvar «v1»],
                App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]);
           (Pcon (SOME (Short «Posn»)) [Pvar «v6»; Pvar «v5»],
            Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «Unknownpt»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Eofpt»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
               (Pcon (SOME (Short «Posn»)) [Pvar «v4»; Pvar «v3»],
                Log Orelse (App (Test (Compare Lt) IntT) [Var (Short «v6»); Var (Short «v4»)])
                  (Log Andalso (App (Test Equal IntT) [Var (Short «v6»); Var (Short «v4»)])
                     (App (Test (Compare Leq) IntT) [Var (Short «v5»); Var (Short «v3»)])))])])) -/
def location_locnle_v : v :=
  Closure (merge_env hol_baseProg_env_71 init_env) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Mat (Ident («namespace».Short (implode (lit "v7"))))
        [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
            App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
          (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
            Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "Posn"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])]),
          (Pcon (some («namespace».Short (implode (lit "Posn"))))
              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
            Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "Unknownpt")))) [],
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "Eofpt")))) [],
                  App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                (Pcon (some («namespace».Short (implode (lit "Posn"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Log Orelse
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v4")))])
                    (Log Andalso
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v6"))),
                          Ident («namespace».Short (implode (lit "v4")))])
                      (App (Test (Compare Leq) IntT)
                        [Ident («namespace».Short (implode (lit "v5"))),
                          Ident («namespace».Short (implode (lit "v3")))])))])]))

/- HOL4: hol_baseProg_env_72 = write «location_locnle» location_locnle_v hol_baseProg_env_71 -/
def hol_baseProg_env_72 : sem_env v :=
  write (implode (lit "location_locnle")) location_locnle_v hol_baseProg_env_71

/- HOL4: hol_baseProg_env_73 =
  write_cons «Nt» (1,TypeStamp «Nt» 52 1) (write_cons «Tok» (1,TypeStamp «Tok» 52 0) hol_baseProg_env_72) -/
def hol_baseProg_env_73 : sem_env v :=
  write_cons (implode (lit "Nt")) (1, TypeStamp (implode (lit "Nt")) 52 1)
    (write_cons (implode (lit "Tok")) (1, TypeStamp (implode (lit "Tok")) 52 0) hol_baseProg_env_72)

/- HOL4: hol_baseProg_env_74 =
  write_cons «Nd» (2,TypeStamp «Nd» 53 1) (write_cons «Lf» (1,TypeStamp «Lf» 53 0) hol_baseProg_env_73) -/
def hol_baseProg_env_74 : sem_env v :=
  write_cons (implode (lit "Nd")) (2, TypeStamp (implode (lit "Nd")) 53 1)
    (write_cons (implode (lit "Lf")) (1, TypeStamp (implode (lit "Lf")) 53 0) hol_baseProg_env_73)

/- HOL4: grammar_ptree_head_v =
  Closure (merge_env hol_baseProg_env_74 init_env) «v8»
    (Mat (Var (Short «v8»))
       [(Pcon (SOME (Short «Lf»)) [Pvar «v3»],
         Mat (Var (Short «v3»)) [(Pcon NONE [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]);
        (Pcon (SOME (Short «Nd»)) [Pvar «v7»; Pvar «v6»],
         Mat (Var (Short «v7»)) [(Pcon NONE [Pvar «v5»; Pvar «v4»],Con (SOME (Short «Nt»)) [Var (Short «v5»)])])]) -/
def grammar_ptree_head_v : v :=
  Closure (merge_env hol_baseProg_env_74 init_env) (implode (lit "v8"))
    (Mat (Ident («namespace».Short (implode (lit "v8"))))
      [(Pcon (some («namespace».Short (implode (lit "Lf")))) [Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Ident («namespace».Short (implode (lit "v2"))))]),
        (Pcon (some («namespace».Short (implode (lit "Nd")))) [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Con (some («namespace».Short (implode (lit "Nt"))))
                  [Ident («namespace».Short (implode (lit "v5")))])])])

/- HOL4: hol_baseProg_env_75 = write «grammar_ptree_head» grammar_ptree_head_v hol_baseProg_env_74 -/
def hol_baseProg_env_75 : sem_env v :=
  write (implode (lit "grammar_ptree_head")) grammar_ptree_head_v hol_baseProg_env_74

/- HOL4: hol_baseProg_env_76 =
  write_cons «Error» (1,TypeStamp «Error» 54 1) (write_cons «Return» (1,TypeStamp «Return» 54 0) hol_baseProg_env_75) -/
def hol_baseProg_env_76 : sem_env v :=
  write_cons (implode (lit "Error")) (1, TypeStamp (implode (lit "Error")) 54 1)
    (write_cons (implode (lit "Return")) (1, TypeStamp (implode (lit "Return")) 54 0) hol_baseProg_env_75)

/- HOL4: errorlogmonad_return_v =
  Closure (merge_env hol_baseProg_env_76 init_env) «v1»
    (Con NONE [Con (SOME (Short «Return»)) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def errorlogmonad_return_v : v :=
  Closure (merge_env hol_baseProg_env_76 init_env) (implode (lit "v1"))
    (Con none
      [Con (some («namespace».Short (implode (lit "Return")))) [Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: hol_baseProg_env_77 = write «errorlogmonad_return» errorlogmonad_return_v hol_baseProg_env_76 -/
def hol_baseProg_env_77 : sem_env v :=
  write (implode (lit "errorlogmonad_return")) errorlogmonad_return_v hol_baseProg_env_76

/- HOL4: list_append_v =
  Recclosure (merge_env hol_baseProg_env_77 init_env)
    [(«list_append»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [Var (Short «v2»); App Opapp [App Opapp [Var (Short «list_append»); Var (Short «v1»)]; Var (Short «v4»)]])]))]
    «list_append» -/
def list_append_v : v :=
  Recclosure (merge_env hol_baseProg_env_77 init_env)
    [(implode (lit "list_append"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v2"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "list_append"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "list_append"))

/- HOL4: hol_baseProg_env_78 = write «list_append» list_append_v hol_baseProg_env_77 -/
def hol_baseProg_env_78 : sem_env v := write (implode (lit "list_append")) list_append_v hol_baseProg_env_77

/- HOL4: errorlogmonad_bind_v =
  Closure (merge_env hol_baseProg_env_78 init_env) «v5»
    (Fun «v6»
       (Mat (Var (Short «v5»))
          [(Pcon NONE [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v4»))
              [(Pcon (SOME (Short «Return»)) [Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «pair_»); Var (Short «id»)];
                      App Opapp [Var (Short «list_append»); Var (Short «v3»)]];
                   App Opapp [Var (Short «v6»); Var (Short «v1»)]]);
               (Pcon (SOME (Short «Error»)) [Pvar «v2»],
                Con NONE [Con (SOME (Short «Error»)) [Var (Short «v2»)]; Var (Short «v3»)])])])) -/
def errorlogmonad_bind_v : v :=
  Closure (merge_env hol_baseProg_env_78 init_env) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v4"))))
              [(Pcon (some («namespace».Short (implode (lit "Return")))) [Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "pair_"))),
                              Ident («namespace».Short (implode (lit "id")))],
                          App Opapp
                            [Ident («namespace».Short (implode (lit "list_append"))),
                              Ident («namespace».Short (implode (lit "v3")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "v6"))),
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Short (implode (lit "Error")))) [Pvar (implode (lit "v2"))],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Error"))))
                        [Ident («namespace».Short (implode (lit "v2")))],
                      Ident («namespace».Short (implode (lit "v3")))])])]))

/- HOL4: hol_baseProg_env_79 = write «errorlogmonad_bind» errorlogmonad_bind_v hol_baseProg_env_78 -/
def hol_baseProg_env_79 : sem_env v :=
  write (implode (lit "errorlogmonad_bind")) errorlogmonad_bind_v hol_baseProg_env_78

/- HOL4: errorlogmonad_log_v =
  Closure (merge_env hol_baseProg_env_79 init_env) «v1»
    (Con NONE
       [Con (SOME (Short «Return»)) [Con NONE []];
        Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]]) -/
def errorlogmonad_log_v : v :=
  Closure (merge_env hol_baseProg_env_79 init_env) (implode (lit "v1"))
    (Con none
      [Con (some («namespace».Short (implode (lit "Return")))) [Con none []],
        Con (some («namespace».Short (implode (lit "::"))))
          [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "[]")))) []]])

/- HOL4: hol_baseProg_env_80 = write «errorlogmonad_log» errorlogmonad_log_v hol_baseProg_env_79 -/
def hol_baseProg_env_80 : sem_env v :=
  write (implode (lit "errorlogmonad_log")) errorlogmonad_log_v hol_baseProg_env_79

/- HOL4: errorlogmonad_error_v =
  Closure (merge_env hol_baseProg_env_80 init_env) «v1»
    (Con NONE [Con (SOME (Short «Error»)) [Var (Short «v1»)]; Con (SOME (Short «[]»)) []]) -/
def errorlogmonad_error_v : v :=
  Closure (merge_env hol_baseProg_env_80 init_env) (implode (lit "v1"))
    (Con none
      [Con (some («namespace».Short (implode (lit "Error")))) [Ident («namespace».Short (implode (lit "v1")))],
        Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: hol_baseProg_env_81 = write «errorlogmonad_error» errorlogmonad_error_v hol_baseProg_env_80 -/
def hol_baseProg_env_81 : sem_env v :=
  write (implode (lit "errorlogmonad_error")) errorlogmonad_error_v hol_baseProg_env_80

/- HOL4: zero_extend_v =
  Closure (merge_env hol_baseProg_env_81 init_env) «v1»
    (Fun «v2»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Long «List» (Short «pad_left»)); App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]];
              Var (Short «v1»)]; Var (Short «v2»)])) -/
def zero_extend_v : v :=
  Closure (merge_env hol_baseProg_env_81 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [App Opapp
            [App Opapp
                [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "pad_left")))),
                  App (Test (Compare Lt) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]],
              Ident («namespace».Short (implode (lit "v1")))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: hol_baseProg_env_82 = write «zero_extend» zero_extend_v hol_baseProg_env_81 -/
def hol_baseProg_env_82 : sem_env v := write (implode (lit "zero_extend")) zero_extend_v hol_baseProg_env_81

/- HOL4: fixwidth_v =
  Closure (merge_env hol_baseProg_env_82 init_env) «v2»
    (Fun «v3»
       (Let (SOME «v1») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v3»)])
          (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Var (Short «v2»)])
             (App Opapp [App Opapp [Var (Short «zero_extend»); Var (Short «v2»)]; Var (Short «v3»)])
             (App Opapp
                [App Opapp
                   [Var (Short «list_drop»);
                    Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Var (Short «v2»)])
                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                         (Var (Short «k»)))]; Var (Short «v3»)])))) -/
def fixwidth_v : v :=
  Closure (merge_env hol_baseProg_env_82 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Let (some (implode (lit "v1")))
        (App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
            Ident («namespace».Short (implode (lit "v3")))])
        (If
          (App (Test (Compare Lt) IntT)
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "zero_extend"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              Ident («namespace».Short (implode (lit "v3")))])
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "list_drop"))),
                  Let (some (implode (lit "k")))
                    (App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])
                    (If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                      (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
              Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: hol_baseProg_env_83 = write «fixwidth» fixwidth_v hol_baseProg_env_82 -/
def hol_baseProg_env_83 : sem_env v := write (implode (lit "fixwidth")) fixwidth_v hol_baseProg_env_82

/- HOL4: shiftr_v =
  Closure (merge_env hol_baseProg_env_83 init_env) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp
             [Var (Short «list_take»);
              Let (SOME «k»)
                (App (Arith Sub IntT)
                   [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]; Var (Short «v1»)])
                (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)))];
           Var (Short «v2»)])) -/
def shiftr_v : v :=
  Closure (merge_env hol_baseProg_env_83 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Short (implode (lit "list_take"))),
              Let (some (implode (lit "k")))
                (App (Arith ast.Sub IntT)
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v1")))])
                (If
                  (App (Test (Compare Lt) IntT)
                    [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                  (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
          Ident («namespace».Short (implode (lit "v2")))]))

/- HOL4: hol_baseProg_env_84 = write «shiftr» shiftr_v hol_baseProg_env_83 -/
def hol_baseProg_env_84 : sem_env v := write (implode (lit "shiftr")) shiftr_v hol_baseProg_env_83

/- HOL4: field_v =
  Closure (merge_env hol_baseProg_env_84 init_env) «v1»
    (Fun «v2»
       (Fun «v3»
          (App Opapp
             [App Opapp
                [Var (Short «fixwidth»);
                 Let (SOME «k»)
                   (App (Arith Sub IntT) [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]; Var (Short «v2»)])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))];
              App Opapp [App Opapp [Var (Short «shiftr»); Var (Short «v3»)]; Var (Short «v2»)]]))) -/
def field_v : v :=
  Closure (merge_env hol_baseProg_env_84 init_env) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "fixwidth"))),
                Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [App (Arith ast.Add IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                    (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "shiftr"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2")))]])))

/- HOL4: hol_baseProg_env_85 = write «field» field_v hol_baseProg_env_84 -/
def hol_baseProg_env_85 : sem_env v := write (implode (lit "field")) field_v hol_baseProg_env_84

/- HOL4: l2n_v =
  Recclosure (merge_env hol_baseProg_env_85 init_env)
    [(«l2n»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App (Arith Add IntT)
               [App (Arith (Mod RoundDown) IntT) [Var (Short «v2»); Var (Short «v3»)];
                App (Arith Mul IntT)
                  [Var (Short «v3»); App Opapp [App Opapp [Var (Short «l2n»); Var (Short «v3»)]; Var (Short «v1»)]]])]))]
    «l2n» -/
def l2n_v : v :=
  Recclosure (merge_env hol_baseProg_env_85 init_env)
    [(implode (lit "l2n"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Lit (IntLit (int_of_num 0))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App (Arith ast.Add IntT)
                  [App (Arith (ast.Mod RoundDown) IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))],
                    App (Arith ast.Mul IntT)
                      [Ident («namespace».Short (implode (lit "v3"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "l2n"))),
                                Ident («namespace».Short (implode (lit "v3")))],
                            Ident («namespace».Short (implode (lit "v1")))]]])]))]
    (implode (lit "l2n"))

/- HOL4: hol_baseProg_env_86 = write «l2n» l2n_v hol_baseProg_env_85 -/
def hol_baseProg_env_86 : sem_env v := write (implode (lit "l2n")) l2n_v hol_baseProg_env_85

/- HOL4: bitify_v =
  Recclosure (merge_env hol_baseProg_env_86 init_env)
    [(«bitify»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v3»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (Var (Short «v2»))
               (App Opapp
                  [App Opapp [Var (Short «bitify»); Con (SOME (Short «::»)) [Lit (IntLit 1); Var (Short «v3»)]];
                   Var (Short «v1»)])
               (App Opapp
                  [App Opapp [Var (Short «bitify»); Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v3»)]];
                   Var (Short «v1»)]))]))] «bitify» -/
def bitify_v : v :=
  Recclosure (merge_env hol_baseProg_env_86 init_env)
    [(implode (lit "bitify"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v3")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If (Ident («namespace».Short (implode (lit "v2"))))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bitify"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v1")))])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "bitify"))),
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "bitify"))

/- HOL4: hol_baseProg_env_87 = write «bitify» bitify_v hol_baseProg_env_86 -/
def hol_baseProg_env_87 : sem_env v := write (implode (lit "bitify")) bitify_v hol_baseProg_env_86

/- HOL4: v2n_v =
  Closure (merge_env hol_baseProg_env_87 init_env) «v1»
    (App Opapp
       [App Opapp [Var (Short «l2n»); Lit (IntLit 2)];
        App Opapp [App Opapp [Var (Short «bitify»); Con (SOME (Short «[]»)) []]; Var (Short «v1»)]]) -/
def v2n_v : v :=
  Closure (merge_env hol_baseProg_env_87 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp [Ident («namespace».Short (implode (lit "l2n"))), Lit (IntLit (int_of_num 2))],
        App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "bitify"))),
                Con (some («namespace».Short (implode (lit "[]")))) []],
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: (∀v. LOCATION_LOCN_TYPE UNKNOWNpt v ⇔ v = Conv (SOME (TypeStamp «Unknownpt» 51 0)) []) ∧
  (∀v. LOCATION_LOCN_TYPE EOFpt v ⇔ v = Conv (SOME (TypeStamp «Eofpt» 51 1)) []) ∧
  ∀x_2_x3_1_ x_1_x3_2_ v.
    LOCATION_LOCN_TYPE (POSN x_2_x3_1_ x_1_x3_2_) v ⇔
    ∃v1_1 v1_2. v = Conv (SOME (TypeStamp «Posn» 51 2)) [v1_1; v1_2] ∧ NUM x_2_x3_1_ v1_1 ∧ NUM x_1_x3_2_ v1_2 -/
def LOCATION_LOCN_TYPE : locn → semanticPrimitives.v → Prop
  | UNKNOWNpt, v => v = Conv (some (TypeStamp (implode (lit "Unknownpt")) 51 0)) []
  | EOFpt, v => v = Conv (some (TypeStamp (implode (lit "Eofpt")) 51 1)) []
  | POSN x_2_x3_1_ x_1_x3_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Posn")) 51 2)) [v1_1, v1_2] ∧ NUM x_2_x3_1_ v1_1 ∧ NUM x_1_x3_2_ v1_2

/- HOL4: hol_baseProg_env_88 = write «v2n» v2n_v hol_baseProg_env_87 -/
def hol_baseProg_env_88 : sem_env v := write (implode (lit "v2n")) v2n_v hol_baseProg_env_87

/- HOL4: (∀a b x_1_x1_1_ v.
     GRAMMAR_SYMBOL_TYPE a b (TOK x_1_x1_1_) v ⇔ ∃v2_1. v = Conv (SOME (TypeStamp «Tok» 52 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a b x_2_x2_1_ v.
    GRAMMAR_SYMBOL_TYPE a b (NT x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Nt» 52 1)) [v1_1] ∧ SUM_TYPE b NUM x_2_x2_1_ v1_1 -/
def GRAMMAR_SYMBOL_TYPE {α β : Type} : (α → semanticPrimitives.v → Prop) → (β → semanticPrimitives.v → Prop) → symbol α β → semanticPrimitives.v → Prop
  | a, b, TOK x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Tok")) 52 0)) [v2_1] ∧ a x_1_x1_1_ v2_1
  | a, b, NT x_2_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Nt")) 52 1)) [v1_1] ∧ SUM_TYPE b NUM x_2_x2_1_ v1_1

/- HOL4: (∀x_1_x1_1_ locs b a v.
     GRAMMAR_PARSETREE_TYPE a b locs (Lf x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Lf» 53 0)) [v2_1] ∧ PAIR_TYPE (GRAMMAR_SYMBOL_TYPE a b) locs x_1_x1_1_ v2_1) ∧
  ∀x_3_x2_1_ x_2_x2_2_ locs b a v.
    GRAMMAR_PARSETREE_TYPE a b locs (Nd x_3_x2_1_ x_2_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Nd» 53 1)) [v1_1; v1_2] ∧ PAIR_TYPE (SUM_TYPE b NUM) locs x_3_x2_1_ v1_1 ∧
      LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b locs) x_2_x2_2_ v1_2 -/
def GRAMMAR_PARSETREE_TYPE {α β locsT : Type} : (α → semanticPrimitives.v → Prop) → (β → semanticPrimitives.v → Prop) → (locsT → semanticPrimitives.v → Prop) → parsetree α β locsT → semanticPrimitives.v → Prop
  | a, b, locs, Lf x_1_x1_1_, v =>
    ∃ v2_1,
      v = Conv (some (TypeStamp (implode (lit "Lf")) 53 0)) [v2_1] ∧
        PAIR_TYPE (GRAMMAR_SYMBOL_TYPE a b) locs x_1_x1_1_ v2_1
  | a, b, locs, Nd x_3_x2_1_ x_2_x2_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Nd")) 53 1)) [v1_1, v1_2] ∧
        PAIR_TYPE (SUM_TYPE b NUM) locs x_3_x2_1_ v1_1 ∧ LIST_TYPE (GRAMMAR_PARSETREE_TYPE a b locs) x_2_x2_2_ v1_2

/- HOL4: (∀a e x_1_x1_1_ v.
     ERRORMONAD_ERROR_TYPE a e (emret x_1_x1_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Return» 54 0)) [v2_1] ∧ a x_1_x1_1_ v2_1) ∧
  ∀a e x_2_x2_1_ v.
    ERRORMONAD_ERROR_TYPE a e (error x_2_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Error» 54 1)) [v1_1] ∧ e x_2_x2_1_ v1_1 -/
def ERRORMONAD_ERROR_TYPE {α ε : Type} : (α → semanticPrimitives.v → Prop) → (ε → semanticPrimitives.v → Prop) → error α ε → semanticPrimitives.v → Prop
  | a, e, error.return x_1_x1_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Return")) 54 0)) [v2_1] ∧ a x_1_x1_1_ v2_1
  | a, e, error.error x_2_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Error")) 54 1)) [v1_1] ∧ e x_2_x2_1_ v1_1

end hol_baseProg
