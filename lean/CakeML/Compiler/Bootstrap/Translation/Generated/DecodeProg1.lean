import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Backend.Serialiser.NumTreeEncDec
import CakeML.Compiler.Bootstrap.Translation.DecodeProg
import CakeML.Compiler.Bootstrap.Translation.InferProg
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
import CakeML.Compiler.Bootstrap.Translation.Generated.InferProg9
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace decodeProg
open HOL
open ast (App Arith CharT Compare Con FromTo Fun Ident If Implode IntLit IntT Let Lit Lt Mat Opapp Pcon Pvar RoundDown Test W64 W8 WordT arith div_round exp op opb pat prim_type test word_size)
open inferProg (inferProg_env_104)
open ml_prog (empty_env init_env merge_env write write_cons write_mod)
open ml_translator (LIST_TYPE NUM)
open mlstring (implode mlstring)
open num_tree_enc_dec (num_tree)
open semanticPrimitives (Closure Conv Recclosure TypeStamp sem_env stamp v)

/- HOL4: dec_next_v =
  Recclosure (merge_env empty_env (merge_env inferProg_env_104 init_env))
    [(«dec_next»,«v4»,
      Fun «v5»
        (Fun «v6»
           (Mat (Var (Short «v6»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Var (Short «v4»); Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
                Let (SOME «v1»)
                  (Let (SOME «k») (App (Arith Sub IntT) [App (FromTo CharT IntT) [Var (Short «v3»)]; Lit (IntLit 32)])
                     (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                        (Var (Short «k»))))
                  (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 30)])
                     (Con NONE
                        [App (Arith Add IntT)
                           [Var (Short «v4»); App (Arith Mul IntT) [Var (Short «v5»); Var (Short «v1»)]];
                         Var (Short «v2»)])
                     (App Opapp
                        [App Opapp
                           [App Opapp
                              [Var (Short «dec_next»);
                               App (Arith Add IntT)
                                 [Var (Short «v4»);
                                  App (Arith Mul IntT)
                                    [Var (Short «v5»);
                                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 30)])
                                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                          (Lit (IntLit 0)) (Var (Short «k»)))]]];
                            App (Arith Mul IntT) [Var (Short «v5»); Lit (IntLit 30)]]; Var (Short «v2»)])))])))]
    «dec_next» -/
def dec_next_v : v :=
  Recclosure (merge_env empty_env (merge_env inferProg_env_104 init_env))
    [(implode (lit "dec_next"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v6"))
            (Mat (Ident («namespace».Short (implode (lit "v6"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Let (some (implode (lit "v1")))
                    (Let (some (implode (lit "k")))
                      (App (Arith ast.Sub IntT)
                        [App (FromTo CharT IntT) [Ident («namespace».Short (implode (lit "v3")))],
                          Lit (IntLit (int_of_num 32))])
                      (If
                        (App (Test (Compare Lt) IntT)
                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))))
                    (If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 30))])
                      (Con none
                        [App (Arith ast.Add IntT)
                            [Ident («namespace».Short (implode (lit "v4"))),
                              App (Arith ast.Mul IntT)
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Ident («namespace».Short (implode (lit "v1")))]],
                          Ident («namespace».Short (implode (lit "v2")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "dec_next"))),
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      App (Arith ast.Mul IntT)
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Let (some (implode (lit "k")))
                                            (App (Arith ast.Sub IntT)
                                              [Ident («namespace».Short (implode (lit "v1"))),
                                                Lit (IntLit (int_of_num 30))])
                                            (If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))]]],
                              App (Arith ast.Mul IntT)
                                [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 30))]],
                          Ident («namespace».Short (implode (lit "v2")))])))])))]
    (implode (lit "dec_next"))

/- HOL4: decodeProg_env = write «dec_next» dec_next_v empty_env -/
def decodeProg_env : sem_env v := write (implode (lit "dec_next")) dec_next_v empty_env

/- HOL4: chars_to_nums_acc_v =
  Recclosure (merge_env decodeProg_env (merge_env inferProg_env_104 init_env))
    [(«chars_to_nums_acc»,«v5»,
      Fun «v4»
        (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v5»)]) (Var (Short «v4»))
           (Let (SOME «v3»)
              (App Opapp
                 [App Opapp [App Opapp [Var (Short «dec_next»); Lit (IntLit 0)]; Lit (IntLit 1)]; Var (Short «v5»)])
              (Mat (Var (Short «v3»))
                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                   App Opapp
                     [App Opapp [Var (Short «chars_to_nums_acc»); Var (Short «v1»)];
                      Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]])]))))] «chars_to_nums_acc» -/
def chars_to_nums_acc_v : v :=
  Recclosure (merge_env decodeProg_env (merge_env inferProg_env_104 init_env))
    [(implode (lit "chars_to_nums_acc"), implode (lit "v5"),
        Fun (implode (lit "v4"))
          (If
            (App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                Ident («namespace».Short (implode (lit "v5")))])
            (Ident («namespace».Short (implode (lit "v4"))))
            (Let (some (implode (lit "v3")))
              (App Opapp
                [App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "dec_next"))), Lit (IntLit (int_of_num 0))],
                      Lit (IntLit (int_of_num 1))],
                  Ident («namespace».Short (implode (lit "v5")))])
              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "chars_to_nums_acc"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v2"))),
                            Ident («namespace».Short (implode (lit "v4")))]])]))))]
    (implode (lit "chars_to_nums_acc"))

/- HOL4: decodeProg_env_0 = write «chars_to_nums_acc» chars_to_nums_acc_v decodeProg_env -/
def decodeProg_env_0 : sem_env v :=
  write (implode (lit "chars_to_nums_acc")) chars_to_nums_acc_v decodeProg_env

/- HOL4: chars_to_nums_v =
  Closure (merge_env decodeProg_env_0 (merge_env inferProg_env_104 init_env)) «v1»
    (App Opapp
       [Var (Long «List» (Short «rev»));
        App Opapp [App Opapp [Var (Short «chars_to_nums_acc»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]) -/
def chars_to_nums_v : v :=
  Closure (merge_env decodeProg_env_0 (merge_env inferProg_env_104 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
        App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "chars_to_nums_acc"))),
                Ident («namespace».Short (implode (lit "v1")))],
            Con (some («namespace».Short (implode (lit "[]")))) []]])

/- HOL4: decodeProg_env_1 = write «chars_to_nums» chars_to_nums_v decodeProg_env_0 -/
def decodeProg_env_1 : sem_env v := write (implode (lit "chars_to_nums")) chars_to_nums_v decodeProg_env_0

/- HOL4: list_dec'_v =
  Recclosure (merge_env decodeProg_env_1 (merge_env inferProg_env_104 init_env))
    [(«list_dec'»,«v9»,
      Fun «v8»
        (Fun «v7»
           (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 0)])
              (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v7»)])
              (Let (SOME «v6») (App Opapp [Var (Short «v8»); Var (Short «v7»)])
                 (Mat (Var (Short «v6»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      Let (SOME «v3»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «list_dec'»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v9»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])]))])))))]
    «list_dec'» -/
def list_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_1 (merge_env inferProg_env_104 init_env))
    [(implode (lit "list_dec'"), implode (lit "v9"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v7"))
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 0))])
              (Con none
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v7")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))])
                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Let (some (implode (lit "v3")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "list_dec'"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))])))))]
    (implode (lit "list_dec'"))

/- HOL4: decodeProg_env_2 = write «list_dec'» list_dec'_v decodeProg_env_1 -/
def decodeProg_env_2 : sem_env v := write (implode (lit "list_dec'")) list_dec'_v decodeProg_env_1

/- HOL4: list_dec_v =
  Closure (merge_env decodeProg_env_2 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «list_dec'»); Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «v1»)])])) -/
def list_dec_v : v :=
  Closure (merge_env decodeProg_env_2 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con none
              [Con (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dec'"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: decodeProg_env_3 = write «list_dec» list_dec_v decodeProg_env_2 -/
def decodeProg_env_3 : sem_env v := write (implode (lit "list_dec")) list_dec_v decodeProg_env_2

/- HOL4: safe_chr_v =
  Closure (merge_env decodeProg_env_3 (merge_env inferProg_env_104 init_env)) «v1»
    (App (FromTo IntT CharT) [App (Arith (Mod RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 256)]]) -/
def safe_chr_v : v :=
  Closure (merge_env decodeProg_env_3 (merge_env inferProg_env_104 init_env)) (implode (lit "v1"))
    (App (FromTo IntT CharT)
      [App (Arith (ast.Mod RoundDown) IntT)
          [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 256))]])

/- HOL4: decodeProg_env_4 = write «safe_chr» safe_chr_v decodeProg_env_3 -/
def decodeProg_env_4 : sem_env v := write (implode (lit "safe_chr")) safe_chr_v decodeProg_env_3

/- HOL4: num_dec_v =
  Closure (merge_env decodeProg_env_4 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (IntLit 0); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con NONE [Var (Short «v2»); Var (Short «v1»)])]) -/
def num_dec_v : v :=
  Closure (merge_env decodeProg_env_4 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con none [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])])

/- HOL4: decodeProg_env_5 = write «num_dec» num_dec_v decodeProg_env_4 -/
def decodeProg_env_5 : sem_env v := write (implode (lit "num_dec")) num_dec_v decodeProg_env_4

/- HOL4: char_dec_v =
  Closure (merge_env decodeProg_env_5 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»); App Opapp [App Opapp [Var (Short «pair_»); Var (Short «safe_chr»)]; Var (Short «id»)]];
           Var (Short «num_dec»)]; Var (Short «v1_x_»)]) -/
def char_dec_v : v :=
  Closure (merge_env decodeProg_env_5 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "safe_chr")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_dec")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_6 = write «char_dec» char_dec_v decodeProg_env_5 -/
def decodeProg_env_6 : sem_env v := write (implode (lit "char_dec")) char_dec_v decodeProg_env_5

/- HOL4: mlstring_dec_v =
  Closure (merge_env decodeProg_env_6 (merge_env inferProg_env_104 init_env)) «v2_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Fun «v1» (App Implode [Var (Short «v1»)])]; Var (Short «id»)]];
           App Opapp [Var (Short «list_dec»); Var (Short «char_dec»)]]; Var (Short «v2_x_»)]) -/
def mlstring_dec_v : v :=
  Closure (merge_env decodeProg_env_6 (merge_env inferProg_env_104 init_env)) (implode (lit "v2_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Fun (implode (lit "v1")) (App Implode [Ident («namespace».Short (implode (lit "v1")))])],
                    Ident («namespace».Short (implode (lit "id")))]],
            App Opapp
              [Ident («namespace».Short (implode (lit "list_dec"))),
                Ident («namespace».Short (implode (lit "char_dec")))]],
        Ident («namespace».Short (implode (lit "v2_x_")))])

/- HOL4: decodeProg_env_7 = write «mlstring_dec» mlstring_dec_v decodeProg_env_6 -/
def decodeProg_env_7 : sem_env v := write (implode (lit "mlstring_dec")) mlstring_dec_v decodeProg_env_6

/- HOL4: decodeProg_env_8 = write_cons «Tree» (2,TypeStamp «Tree» 182 0) decodeProg_env_7 -/
def decodeProg_env_8 : sem_env v :=
  write_cons (implode (lit "Tree")) (2, TypeStamp (implode (lit "Tree")) 182 0) decodeProg_env_7

/- HOL4: list_dec'_1_v =
  Closure (merge_env decodeProg_env_8 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
            App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v3»)]; Var (Short «v1»)])])) -/
def list_dec'_1_v : v :=
  Closure (merge_env decodeProg_env_8 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: decodeProg_env_9 = write «list_dec'_1» list_dec'_1_v decodeProg_env_8 -/
def decodeProg_env_9 : sem_env v := write (implode (lit "list_dec'_1")) list_dec'_1_v decodeProg_env_8

/- HOL4: chr_dec'_v =
  Closure (merge_env decodeProg_env_9 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 256)])
           (App (FromTo IntT CharT) [Var (Short «v2»)]) (Lit (Char #" ")))]) -/
def chr_dec'_v : v :=
  Closure (merge_env decodeProg_env_9 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 256))])
            (App (FromTo IntT CharT) [Ident («namespace».Short (implode (lit "v2")))]) (Lit (ast.Char (CHR 32))))])

/- HOL4: decodeProg_env_10 = write «chr_dec'» chr_dec'_v decodeProg_env_9 -/
def decodeProg_env_10 : sem_env v := write (implode (lit "chr_dec'")) chr_dec'_v decodeProg_env_9

/- HOL4: nth_1_v =
  Recclosure (merge_env decodeProg_env_10 (merge_env inferProg_env_104 init_env))
    [(«nth_1»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Tree»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v2»))
               (App Opapp
                  [App Opapp
                     [Var (Short «nth_1»);
                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                           (Var (Short «k»)))]; Var (Short «v1»)]))]))] «nth_1» -/
def nth_1_v : v :=
  Recclosure (merge_env decodeProg_env_10 (merge_env inferProg_env_104 init_env))
    [(implode (lit "nth_1"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Tree"))))
                  [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (Ident («namespace».Short (implode (lit "v2"))))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "nth_1"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "nth_1"))

/- HOL4: decodeProg_env_11 = write «nth_1» nth_1_v decodeProg_env_10 -/
def decodeProg_env_11 : sem_env v := write (implode (lit "nth_1")) nth_1_v decodeProg_env_10

/- HOL4: mlstring_dec'_v =
  Closure (merge_env decodeProg_env_11 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         App Implode
           [App Opapp
              [App Opapp [Var (Short «list_dec'_1»); Var (Short «chr_dec'»)];
               App Opapp [App Opapp [Var (Short «nth_1»); Lit (IntLit 0)]; Var (Short «v1»)]]])]) -/
def mlstring_dec'_v : v :=
  Closure (merge_env decodeProg_env_11 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App Implode
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "list_dec'_1"))),
                      Ident («namespace».Short (implode (lit "chr_dec'")))],
                  App Opapp
                    [App Opapp [Ident («namespace».Short (implode (lit "nth_1"))), Lit (IntLit (int_of_num 0))],
                      Ident («namespace».Short (implode (lit "v1")))]]])])

/- HOL4: decodeProg_env_12 = write «mlstring_dec'» mlstring_dec'_v decodeProg_env_11 -/
def decodeProg_env_12 : sem_env v := write (implode (lit "mlstring_dec'")) mlstring_dec'_v decodeProg_env_11

/- HOL4: list_dec'_2_v =
  Recclosure (merge_env decodeProg_env_12 (merge_env inferProg_env_104 init_env))
    [(«list_dec'_2»,«v9»,
      Fun «v8»
        (Fun «v7»
           (If (App (Test Equal IntT) [Var (Short «v9»); Lit (IntLit 0)])
              (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v7»)])
              (Let (SOME «v6») (App Opapp [Var (Short «v8»); Var (Short «v7»)])
                 (Mat (Var (Short «v6»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      Let (SOME «v3»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «list_dec'_2»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v9»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE [Con (SOME (Short «::»)) [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])]))])))))]
    «list_dec'_2» -/
def list_dec'_2_v : v :=
  Recclosure (merge_env decodeProg_env_12 (merge_env inferProg_env_104 init_env))
    [(implode (lit "list_dec'_2"), implode (lit "v9"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v7"))
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 0))])
              (Con none
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Ident («namespace».Short (implode (lit "v7")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v7")))])
                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Let (some (implode (lit "v3")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "list_dec'_2"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v9"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))])))))]
    (implode (lit "list_dec'_2"))

/- HOL4: decodeProg_env_13 = write «list_dec'_2» list_dec'_2_v decodeProg_env_12 -/
def decodeProg_env_13 : sem_env v := write (implode (lit "list_dec'_2")) list_dec'_2_v decodeProg_env_12

/- HOL4: num_dec'_v =
  Closure (merge_env decodeProg_env_13 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»)) [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def num_dec'_v : v :=
  Closure (merge_env decodeProg_env_13 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: decodeProg_env_14 = write «num_dec'» num_dec'_v decodeProg_env_13 -/
def decodeProg_env_14 : sem_env v := write (implode (lit "num_dec'")) num_dec'_v decodeProg_env_13

/- HOL4: int_dec'_v =
  Closure (merge_env decodeProg_env_14 (merge_env inferProg_env_104 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v4»)])])]) -/
def int_dec'_v : v :=
  Closure (merge_env decodeProg_env_14 (merge_env inferProg_env_104 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App (Arith ast.Sub IntT)
                  [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v4")))])])])

/- HOL4: decodeProg_env_15 = write «int_dec'» int_dec'_v decodeProg_env_14 -/
def decodeProg_env_15 : sem_env v := write (implode (lit "int_dec'")) int_dec'_v decodeProg_env_14

/- HOL4: word64_dec'_v =
  Closure (merge_env decodeProg_env_15 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],App (FromTo IntT (WordT W64)) [Var (Short «v2»)])]) -/
def word64_dec'_v : v :=
  Closure (merge_env decodeProg_env_15 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v2")))])])

/- HOL4: decodeProg_env_16 = write «word64_dec'» word64_dec'_v decodeProg_env_15 -/
def decodeProg_env_16 : sem_env v := write (implode (lit "word64_dec'")) word64_dec'_v decodeProg_env_15

/- HOL4: closlang_const_dec'_v =
  Recclosure (merge_env decodeProg_env_16 (merge_env inferProg_env_104 init_env))
    [(«closlang_const_dec'»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «Tree»)) [Pvar «v3»; Pvar «v2»],
          If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
            (Con (SOME (Long «explorerProg» (Short «Constcons»)))
               [App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_1»); Lit (IntLit 0)]; Var (Short «v2»)]];
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v1» (App Opapp [Var (Short «closlang_const_dec'»); Var (Short «v1»)])];
                   App Opapp
                     [App Opapp [Var (Short «list_dec'_1»); Var (Short «id»)];
                      App Opapp [App Opapp [Var (Short «nth_1»); Lit (IntLit 1)]; Var (Short «v2»)]]]])
            (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 1)])
               (Con (SOME (Long «explorerProg» (Short «Constint»)))
                  [App Opapp
                     [Var (Short «int_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_1»); Lit (IntLit 0)]; Var (Short «v2»)]]])
               (If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 2)])
                  (Con (SOME (Long «explorerProg» (Short «Conststr»)))
                     [App Opapp
                        [Var (Short «mlstring_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_1»); Lit (IntLit 0)]; Var (Short «v2»)]]])
                  (Con (SOME (Long «explorerProg» (Short «Constword64»)))
                     [App Opapp
                        [Var (Short «word64_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_1»); Lit (IntLit 0)]; Var (Short «v2»)]]]))))])]
    «closlang_const_dec'» -/
def closlang_const_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_16 (merge_env inferProg_env_104 init_env))
    [(implode (lit "closlang_const_dec'"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "Tree"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constcons")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_1"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v2")))]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v1"))
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "closlang_const_dec'"))),
                                  Ident («namespace».Short (implode (lit "v1")))])],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "list_dec'_1"))),
                                Ident («namespace».Short (implode (lit "id")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_1"))), Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v2")))]]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Constint")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "int_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_1"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v2")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 2))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Conststr")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "mlstring_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_1"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v2")))]]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg"))
                          («namespace».Short (implode (lit "Constword64")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word64_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_1"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v2")))]]]))))])]
    (implode (lit "closlang_const_dec'"))

/- HOL4: decodeProg_env_17 = write «closlang_const_dec'» closlang_const_dec'_v decodeProg_env_16 -/
def decodeProg_env_17 : sem_env v :=
  write (implode (lit "closlang_const_dec'")) closlang_const_dec'_v decodeProg_env_16

/- HOL4: num_tree_dec'_v =
  Recclosure (merge_env decodeProg_env_17 (merge_env inferProg_env_104 init_env))
    [(«num_tree_dec'»,«v11»,
      Fun «v12»
        (If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
           (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v12»)])
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v12»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v12»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                    Let (SOME «v6»)
                      (App Opapp [App Opapp [Var (Short «num_tree_dec'»); Var (Short «v8»)]; Var (Short «v7»)])
                      (Mat (Var (Short «v6»))
                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                           Let (SOME «v3»)
                             (App Opapp
                                [App Opapp
                                   [Var (Short «num_tree_dec'»);
                                    Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v11»); Lit (IntLit 1)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                         (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v4»)])
                             (Mat (Var (Short «v3»))
                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                  Con NONE
                                    [Con (SOME (Short «::»))
                                       [Con (SOME (Short «Tree»)) [Var (Short «v10»); Var (Short «v5»)];
                                        Var (Short «v2»)]; Var (Short «v1»)])]))]))])])))] «num_tree_dec'» -/
def num_tree_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_17 (merge_env inferProg_env_104 init_env))
    [(implode (lit "num_tree_dec'"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
            (Con none
              [Con (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v12")))])
            (Mat (Ident («namespace».Short (implode (lit "v12"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v12")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v12")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Let (some (implode (lit "v6")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "num_tree_dec'"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          (Mat (Ident («namespace».Short (implode (lit "v6"))))
                            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                Let (some (implode (lit "v3")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "num_tree_dec'"))),
                                          Let (some (implode (lit "k")))
                                            (App (Arith ast.Sub IntT)
                                              [Ident («namespace».Short (implode (lit "v11"))),
                                                Lit (IntLit (int_of_num 1))])
                                            (If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))],
                                      Ident («namespace».Short (implode (lit "v4")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Tree"))))
                                                  [Ident («namespace».Short (implode (lit "v10"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v1")))])]))]))])])))]
    (implode (lit "num_tree_dec'"))

/- HOL4: decodeProg_env_18 = write «num_tree_dec'» num_tree_dec'_v decodeProg_env_17 -/
def decodeProg_env_18 : sem_env v := write (implode (lit "num_tree_dec'")) num_tree_dec'_v decodeProg_env_17

/- HOL4: num_tree_dec_v =
  Closure (merge_env decodeProg_env_18 (merge_env inferProg_env_104 init_env)) «v5»
    (Mat (App Opapp [App Opapp [Var (Short «num_tree_dec'»); Lit (IntLit 1)]; Var (Short «v5»)])
       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE [Con (SOME (Short «Tree»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]; Var (Short «v3»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con NONE [Var (Short «v2»); Var (Short «v3»)])])]) -/
def num_tree_dec_v : v :=
  Closure (merge_env decodeProg_env_18 (merge_env inferProg_env_104 init_env)) (implode (lit "v5"))
    (Mat
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "num_tree_dec'"))), Lit (IntLit (int_of_num 1))],
          Ident («namespace».Short (implode (lit "v5")))])
      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "Tree"))))
                      [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []],
                    Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))])])])

/- HOL4: decodeProg_env_19 = write «num_tree_dec» num_tree_dec_v decodeProg_env_18 -/
def decodeProg_env_19 : sem_env v := write (implode (lit "num_tree_dec")) num_tree_dec_v decodeProg_env_18

/- HOL4: closlang_const_dec_v =
  Closure (merge_env decodeProg_env_19 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp [App Opapp [Var (Short «pair_»); Var (Short «closlang_const_dec'»)]; Var (Short «id»)]];
           Var (Short «num_tree_dec»)]; Var (Short «v1_x_»)]) -/
def closlang_const_dec_v : v :=
  Closure (merge_env decodeProg_env_19 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "closlang_const_dec'")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_tree_dec")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_20 = write «closlang_const_dec» closlang_const_dec_v decodeProg_env_19 -/
def decodeProg_env_20 : sem_env v :=
  write (implode (lit "closlang_const_dec")) closlang_const_dec_v decodeProg_env_19

/- HOL4: unit_dec_v =
  Closure (merge_env decodeProg_env_20 (merge_env inferProg_env_104 init_env)) «v1»
    (Con NONE [Con NONE []; Var (Short «v1»)]) -/
def unit_dec_v : v :=
  Closure (merge_env decodeProg_env_20 (merge_env inferProg_env_104 init_env)) (implode (lit "v1"))
    (Con none [Con none [], Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: decodeProg_env_21 = write «unit_dec» unit_dec_v decodeProg_env_20 -/
def decodeProg_env_21 : sem_env v := write (implode (lit "unit_dec")) unit_dec_v decodeProg_env_20

/- HOL4: num_dec_1_v =
  Closure (merge_env decodeProg_env_21 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «[]»)) [],Con NONE [Lit (IntLit 0); Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con NONE [Var (Short «v2»); Var (Short «v1»)])]) -/
def num_dec_1_v : v :=
  Closure (merge_env decodeProg_env_21 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con none [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con none [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])])

/- HOL4: decodeProg_env_22 = write «num_dec_1» num_dec_1_v decodeProg_env_21 -/
def decodeProg_env_22 : sem_env v := write (implode (lit "num_dec_1")) num_dec_1_v decodeProg_env_21

/- HOL4: list_dec_1_v =
  Closure (merge_env decodeProg_env_22 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «list_dec'_2»); Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «v1»)])])) -/
def list_dec_1_v : v :=
  Closure (merge_env decodeProg_env_22 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con none
              [Con (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dec'_2"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: decodeProg_env_23 = write «list_dec_1» list_dec_1_v decodeProg_env_22 -/
def decodeProg_env_23 : sem_env v := write (implode (lit "list_dec_1")) list_dec_1_v decodeProg_env_22

/- HOL4: bool_dec_v =
  Closure (merge_env decodeProg_env_23 (merge_env inferProg_env_104 init_env)) «v2_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp
                [App Opapp [Var (Short «pair_»); Fun «v1» (App (Test Equal IntT) [Lit (IntLit 1); Var (Short «v1»)])];
                 Var (Short «id»)]]; Var (Short «num_dec_1»)]; Var (Short «v2_x_»)]) -/
def bool_dec_v : v :=
  Closure (merge_env decodeProg_env_23 (merge_env inferProg_env_104 init_env)) (implode (lit "v2_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Fun (implode (lit "v1"))
                          (App (Test ast.Equal IntT)
                            [Lit (IntLit (int_of_num 1)), Ident («namespace».Short (implode (lit "v1")))])],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_dec_1")))],
        Ident («namespace».Short (implode (lit "v2_x_")))])

/- HOL4: decodeProg_env_24 = write «bool_dec» bool_dec_v decodeProg_env_23 -/
def decodeProg_env_24 : sem_env v := write (implode (lit "bool_dec")) bool_dec_v decodeProg_env_23

/- HOL4: int_dec_v =
  Closure (merge_env decodeProg_env_24 (merge_env inferProg_env_104 init_env)) «v2_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp
                [App Opapp
                   [Var (Short «pair_»);
                    Fun «v1»
                      (If (App Opapp [Var (Short «odd»); Var (Short «v1»)])
                         (App (Arith Sub IntT)
                            [Lit (IntLit 0); App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]])
                         (App (Arith (Div RoundDown) IntT) [Var (Short «v1»); Lit (IntLit 2)]))]; Var (Short «id»)]];
           Var (Short «num_dec_1»)]; Var (Short «v2_x_»)]) -/
def int_dec_v : v :=
  Closure (merge_env decodeProg_env_24 (merge_env inferProg_env_104 init_env)) (implode (lit "v2_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Fun (implode (lit "v1"))
                          (If
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "odd"))),
                                Ident («namespace».Short (implode (lit "v1")))])
                            (App (Arith ast.Sub IntT)
                              [Lit (IntLit (int_of_num 0)),
                                App (Arith (ast.Div RoundDown) IntT)
                                  [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]])
                            (App (Arith (ast.Div RoundDown) IntT)
                              [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 2))]))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_dec_1")))],
        Ident («namespace».Short (implode (lit "v2_x_")))])

/- HOL4: decodeProg_env_25 = write «int_dec» int_dec_v decodeProg_env_24 -/
def decodeProg_env_25 : sem_env v := write (implode (lit "int_dec")) int_dec_v decodeProg_env_24

/- HOL4: word_dec_v =
  Closure (merge_env decodeProg_env_25 (merge_env inferProg_env_104 init_env)) «v2_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp
                [App Opapp [Var (Short «pair_»); Fun «v1» (App (FromTo IntT (WordT W8)) [Var (Short «v1»)])];
                 Var (Short «id»)]]; Var (Short «num_dec_1»)]; Var (Short «v2_x_»)]) -/
def word_dec_v : v :=
  Closure (merge_env decodeProg_env_25 (merge_env inferProg_env_104 init_env)) (implode (lit "v2_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Fun (implode (lit "v1"))
                          (App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v1")))])],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_dec_1")))],
        Ident («namespace».Short (implode (lit "v2_x_")))])

/- HOL4: decodeProg_env_26 = write «word8_dec» word_dec_v decodeProg_env_25 -/
def decodeProg_env_26 : sem_env v := write (implode (lit "word8_dec")) word_dec_v decodeProg_env_25

/- HOL4: word_dec_v_0 =
  Closure (merge_env decodeProg_env_26 (merge_env inferProg_env_104 init_env)) «v2_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»);
              App Opapp
                [App Opapp [Var (Short «pair_»); Fun «v1» (App (FromTo IntT (WordT W64)) [Var (Short «v1»)])];
                 Var (Short «id»)]]; Var (Short «num_dec_1»)]; Var (Short «v2_x_»)]) -/
def word_dec_v_0 : v :=
  Closure (merge_env decodeProg_env_26 (merge_env inferProg_env_104 init_env)) (implode (lit "v2_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Fun (implode (lit "v1"))
                          (App (FromTo IntT (WordT W64)) [Ident («namespace».Short (implode (lit "v1")))])],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_dec_1")))],
        Ident («namespace».Short (implode (lit "v2_x_")))])

/- HOL4: decodeProg_env_27 = write «word64_dec» word_dec_v_0 decodeProg_env_26 -/
def decodeProg_env_27 : sem_env v := write (implode (lit "word64_dec")) word_dec_v_0 decodeProg_env_26

/- HOL4: char_dec_1_v =
  Closure (merge_env decodeProg_env_27 (merge_env inferProg_env_104 init_env)) «v1_x_»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «o»); App Opapp [App Opapp [Var (Short «pair_»); Var (Short «safe_chr»)]; Var (Short «id»)]];
           Var (Short «num_dec_1»)]; Var (Short «v1_x_»)]) -/
def char_dec_1_v : v :=
  Closure (merge_env decodeProg_env_27 (merge_env inferProg_env_104 init_env)) (implode (lit "v1_x_"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "o"))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pair_"))),
                        Ident («namespace».Short (implode (lit "safe_chr")))],
                    Ident («namespace».Short (implode (lit "id")))]],
            Ident («namespace».Short (implode (lit "num_dec_1")))],
        Ident («namespace».Short (implode (lit "v1_x_")))])

/- HOL4: decodeProg_env_28 = write «char_dec_1» char_dec_1_v decodeProg_env_27 -/
def decodeProg_env_28 : sem_env v := write (implode (lit "char_dec_1")) char_dec_1_v decodeProg_env_27

/- HOL4: prod_dec_v =
  Closure (merge_env decodeProg_env_28 (merge_env inferProg_env_104 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (Let (SOME «v6») (App Opapp [Var (Short «v7»); Var (Short «v9»)])
             (Mat (Var (Short «v6»))
                [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                  Let (SOME «v3») (App Opapp [Var (Short «v8»); Var (Short «v4»)])
                    (Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con NONE [Con NONE [Var (Short «v5»); Var (Short «v2»)]; Var (Short «v1»)])]))])))) -/
def prod_dec_v : v :=
  Closure (merge_env decodeProg_env_28 (merge_env inferProg_env_104 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (Let (some (implode (lit "v6")))
          (App Opapp [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v9")))])
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Let (some (implode (lit "v3")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v8"))), Ident («namespace».Short (implode (lit "v4")))])
                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        Con none
                          [Con none
                              [Ident («namespace».Short (implode (lit "v5"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v1")))])]))]))))

/- HOL4: decodeProg_env_29 = write «prod_dec» prod_dec_v decodeProg_env_28 -/
def decodeProg_env_29 : sem_env v := write (implode (lit "prod_dec")) prod_dec_v decodeProg_env_28

/- HOL4: option_dec_v =
  Closure (merge_env decodeProg_env_29 (merge_env inferProg_env_104 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «None»)) []; Var (Short «v5»)]);
           (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
            If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)])
              (Con NONE [Con (SOME (Short «None»)) []; Var (Short «v2»)])
              (App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «pair_»); Fun «v1» (Con (SOME (Short «Some»)) [Var (Short «v1»)])];
                     Var (Short «id»)]; App Opapp [Var (Short «v4»); Var (Short «v2»)]]))])) -/
def option_dec_v : v :=
  Closure (merge_env decodeProg_env_29 (merge_env inferProg_env_104 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con none
              [Con (some («namespace».Short (implode (lit "None")))) [],
                Ident («namespace».Short (implode (lit "v5")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
            If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
              (Con none
                [Con (some («namespace».Short (implode (lit "None")))) [],
                  Ident («namespace».Short (implode (lit "v2")))])
              (App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "pair_"))),
                          Fun (implode (lit "v1"))
                            (Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v1")))])],
                      Ident («namespace».Short (implode (lit "id")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "v4"))),
                      Ident («namespace».Short (implode (lit "v2")))]]))]))

/- HOL4: decodeProg_env_30 = write «option_dec» option_dec_v decodeProg_env_29 -/
def decodeProg_env_30 : sem_env v := write (implode (lit "option_dec")) option_dec_v decodeProg_env_29

/- HOL4: sum_dec_v =
  Closure (merge_env decodeProg_env_30 (merge_env inferProg_env_104 init_env)) «v6»
    (Fun «v7»
       (Fun «v8»
          (Mat (Var (Short «v8»))
             [(Pcon (SOME (Short «[]»)) [],
               App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «pair_»); Fun «v1» (Con (SOME (Short «Inl»)) [Var (Short «v1»)])];
                     Var (Short «id»)]; App Opapp [Var (Short «v6»); Var (Short «v8»)]]);
              (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
               If (App (Test Equal IntT) [Var (Short «v5»); Lit (IntLit 0)])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «pair_»); Fun «v2» (Con (SOME (Short «Inl»)) [Var (Short «v2»)])];
                        Var (Short «id»)]; App Opapp [Var (Short «v6»); Var (Short «v4»)]])
                 (App Opapp
                    [App Opapp
                       [App Opapp [Var (Short «pair_»); Fun «v3» (Con (SOME (Short «Inr»)) [Var (Short «v3»)])];
                        Var (Short «id»)]; App Opapp [Var (Short «v7»); Var (Short «v4»)]]))]))) -/
def sum_dec_v : v :=
  Closure (merge_env decodeProg_env_30 (merge_env inferProg_env_104 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v7"))
      (Fun (implode (lit "v8"))
        (Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App Opapp
                [App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "pair_"))),
                          Fun (implode (lit "v1"))
                            (Con (some («namespace».Short (implode (lit "Inl"))))
                              [Ident («namespace».Short (implode (lit "v1")))])],
                      Ident («namespace».Short (implode (lit "id")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v5"))), Lit (IntLit (int_of_num 0))])
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pair_"))),
                            Fun (implode (lit "v2"))
                              (Con (some («namespace».Short (implode (lit "Inl"))))
                                [Ident («namespace».Short (implode (lit "v2")))])],
                        Ident («namespace».Short (implode (lit "id")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v4")))]])
                (App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pair_"))),
                            Fun (implode (lit "v3"))
                              (Con (some («namespace».Short (implode (lit "Inr"))))
                                [Ident («namespace».Short (implode (lit "v3")))])],
                        Ident («namespace».Short (implode (lit "id")))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Ident («namespace».Short (implode (lit "v4")))]]))])))

/- HOL4: decodeProg_env_31 = write «sum_dec» sum_dec_v decodeProg_env_30 -/
def decodeProg_env_31 : sem_env v := write (implode (lit "sum_dec")) sum_dec_v decodeProg_env_30

/- HOL4: spt_dec'_v =
  Recclosure (merge_env decodeProg_env_31 (merge_env inferProg_env_104 init_env))
    [(«spt_dec'»,«v22»,
      Fun «v21»
        (Fun «v23»
           (Mat (Var (Short «v23»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «Ln»)) []; Var (Short «v23»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],
                If (App (Test Equal IntT) [Var (Short «v20»); Lit (IntLit 0)])
                  (Con NONE [Con (SOME (Short «Ln»)) []; Var (Short «v19»)])
                  (If (App (Test Equal IntT) [Var (Short «v20»); Lit (IntLit 1)])
                     (Let (SOME «v3») (App Opapp [Var (Short «v21»); Var (Short «v19»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE [Con (SOME (Short «Ls»)) [Var (Short «v2»)]; Var (Short «v1»)])]))
                     (If (App (Test Equal IntT) [Var (Short «v22»); Lit (IntLit 0)])
                        (Con NONE [Con (SOME (Short «Ln»)) []; Var (Short «v19»)])
                        (If (App (Test Equal IntT) [Var (Short «v20»); Lit (IntLit 2)])
                           (Let (SOME «v9»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «spt_dec'»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v22»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v21»)];
                                  Var (Short «v19»)])
                              (Mat (Var (Short «v9»))
                                 [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                   Let (SOME «v6»)
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «spt_dec'»);
                                               Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v22»); Lit (IntLit 1)])
                                                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                    (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v21»)];
                                         Var (Short «v7»)])
                                     (Mat (Var (Short «v6»))
                                        [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                          Con NONE
                                            [Con (SOME (Short «Bn»)) [Var (Short «v8»); Var (Short «v5»)];
                                             Var (Short «v4»)])]))]))
                           (Let (SOME «v18»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [Var (Short «spt_dec'»);
                                        Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v22»); Lit (IntLit 1)])
                                          (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                             (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v21»)];
                                  Var (Short «v19»)])
                              (Mat (Var (Short «v18»))
                                 [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                   Let (SOME «v15») (App Opapp [Var (Short «v21»); Var (Short «v16»)])
                                     (Mat (Var (Short «v15»))
                                        [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                          Let (SOME «v12»)
                                            (App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «spt_dec'»);
                                                      Let (SOME «k»)
                                                        (App (Arith Sub IntT) [Var (Short «v22»); Lit (IntLit 1)])
                                                        (If
                                                           (App (Test (Compare Lt) IntT)
                                                              [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                                           (Var (Short «k»)))]; Var (Short «v21»)]; Var (Short «v13»)])
                                            (Mat (Var (Short «v12»))
                                               [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                                 Con NONE
                                                   [Con (SOME (Short «Bs»))
                                                      [Var (Short «v17»); Var (Short «v14»); Var (Short «v11»)];
                                                    Var (Short «v10»)])]))]))]))))))])))] «spt_dec'» -/
def spt_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_31 (merge_env inferProg_env_104 init_env))
    [(implode (lit "spt_dec'"), implode (lit "v22"),
        Fun (implode (lit "v21"))
          (Fun (implode (lit "v23"))
            (Mat (Ident («namespace».Short (implode (lit "v23"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Ident («namespace».Short (implode (lit "v23")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 0))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "Ln")))) [],
                        Ident («namespace».Short (implode (lit "v19")))])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 1))])
                      (Let (some (implode (lit "v3")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "v21"))),
                            Ident («namespace».Short (implode (lit "v19")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con (some («namespace».Short (implode (lit "Ls"))))
                                    [Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v22"))), Lit (IntLit (int_of_num 0))])
                        (Con none
                          [Con (some («namespace».Short (implode (lit "Ln")))) [],
                            Ident («namespace».Short (implode (lit "v19")))])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v20"))), Lit (IntLit (int_of_num 2))])
                          (Let (some (implode (lit "v9")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "spt_dec'"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v22"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v21")))],
                                Ident («namespace».Short (implode (lit "v19")))])
                            (Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                  Let (some (implode (lit "v6")))
                                    (App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "spt_dec'"))),
                                                Let (some (implode (lit "k")))
                                                  (App (Arith ast.Sub IntT)
                                                    [Ident («namespace».Short (implode (lit "v22"))),
                                                      Lit (IntLit (int_of_num 1))])
                                                  (If
                                                    (App (Test (Compare Lt) IntT)
                                                      [Ident («namespace».Short (implode (lit "k"))),
                                                        Lit (IntLit (int_of_num 0))])
                                                    (Lit (IntLit (int_of_num 0)))
                                                    (Ident («namespace».Short (implode (lit "k")))))],
                                            Ident («namespace».Short (implode (lit "v21")))],
                                        Ident («namespace».Short (implode (lit "v7")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                      [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                          Con none
                                            [Con (some («namespace».Short (implode (lit "Bn"))))
                                                [Ident («namespace».Short (implode (lit "v8"))),
                                                  Ident («namespace».Short (implode (lit "v5")))],
                                              Ident («namespace».Short (implode (lit "v4")))])]))]))
                          (Let (some (implode (lit "v18")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "spt_dec'"))),
                                        Let (some (implode (lit "k")))
                                          (App (Arith ast.Sub IntT)
                                            [Ident («namespace».Short (implode (lit "v22"))),
                                              Lit (IntLit (int_of_num 1))])
                                          (If
                                            (App (Test (Compare Lt) IntT)
                                              [Ident («namespace».Short (implode (lit "k"))),
                                                Lit (IntLit (int_of_num 0))])
                                            (Lit (IntLit (int_of_num 0)))
                                            (Ident («namespace».Short (implode (lit "k")))))],
                                    Ident («namespace».Short (implode (lit "v21")))],
                                Ident («namespace».Short (implode (lit "v19")))])
                            (Mat (Ident («namespace».Short (implode (lit "v18"))))
                              [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                  Let (some (implode (lit "v15")))
                                    (App Opapp
                                      [Ident («namespace».Short (implode (lit "v21"))),
                                        Ident («namespace».Short (implode (lit "v16")))])
                                    (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                      [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                          Let (some (implode (lit "v12")))
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "spt_dec'"))),
                                                        Let (some (implode (lit "k")))
                                                          (App (Arith ast.Sub IntT)
                                                            [Ident («namespace».Short (implode (lit "v22"))),
                                                              Lit (IntLit (int_of_num 1))])
                                                          (If
                                                            (App (Test (Compare Lt) IntT)
                                                              [Ident («namespace».Short (implode (lit "k"))),
                                                                Lit (IntLit (int_of_num 0))])
                                                            (Lit (IntLit (int_of_num 0)))
                                                            (Ident («namespace».Short (implode (lit "k")))))],
                                                    Ident («namespace».Short (implode (lit "v21")))],
                                                Ident («namespace».Short (implode (lit "v13")))])
                                            (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                              [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                                                  Con none
                                                    [Con (some («namespace».Short (implode (lit "Bs"))))
                                                        [Ident («namespace».Short (implode (lit "v17"))),
                                                          Ident («namespace».Short (implode (lit "v14"))),
                                                          Ident («namespace».Short (implode (lit "v11")))],
                                                      Ident
                                                        («namespace».Short (implode (lit "v10")))])]))]))]))))))])))]
    (implode (lit "spt_dec'"))

/- HOL4: decodeProg_env_32 = write «spt_dec'» spt_dec'_v decodeProg_env_31 -/
def decodeProg_env_32 : sem_env v := write (implode (lit "spt_dec'")) spt_dec'_v decodeProg_env_31

/- HOL4: spt_dec''_v =
  Closure (merge_env decodeProg_env_32 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «Ln»)) []; Var (Short «v4»)]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «spt_dec'»); Var (Short «v2»)]; Var (Short «v3»)]; Var (Short «v1»)])])) -/
def spt_dec''_v : v :=
  Closure (merge_env decodeProg_env_32 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con none
              [Con (some («namespace».Short (implode (lit "Ln")))) [], Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "spt_dec'"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: decodeProg_env_33 = write «spt_dec''» spt_dec''_v decodeProg_env_32 -/
def decodeProg_env_33 : sem_env v := write (implode (lit "spt_dec''")) spt_dec''_v decodeProg_env_32

/- HOL4: spt_dec_v =
  Closure (merge_env decodeProg_env_33 (merge_env inferProg_env_104 init_env)) «v4»
    (App Opapp
       [App Opapp
          [Var (Short «o»);
           App Opapp
             [App Opapp
                [Var (Short «pair_»);
                 Fun «v3»
                   (Mat (Var (Short «v3»))
                      [(Pcon (SOME (Short «Inl»)) [Pvar «v1»],
                        App Opapp [Var (Short «sptree_fromalist»); Var (Short «v1»)]);
                       (Pcon (SOME (Short «Inr»)) [Pvar «v2»],Var (Short «v2»))])]; Var (Short «id»)]];
        App Opapp
          [App Opapp
             [Var (Short «sum_dec»);
              App Opapp
                [Var (Short «list_dec_1»);
                 App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)]; Var (Short «v4»)]]];
           App Opapp [Var (Short «spt_dec''»); Var (Short «v4»)]]]) -/
def spt_dec_v : v :=
  Closure (merge_env decodeProg_env_33 (merge_env inferProg_env_104 init_env)) (implode (lit "v4"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "o"))),
            App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "pair_"))),
                    Fun (implode (lit "v3"))
                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon (some («namespace».Short (implode (lit "Inl")))) [Pvar (implode (lit "v1"))],
                            App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_fromalist"))),
                                Ident («namespace».Short (implode (lit "v1")))]),
                          (Pcon (some («namespace».Short (implode (lit "Inr")))) [Pvar (implode (lit "v2"))],
                            Ident («namespace».Short (implode (lit "v2"))))])],
                Ident («namespace».Short (implode (lit "id")))]],
        App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sum_dec"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "list_dec_1"))),
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "prod_dec"))),
                            Ident («namespace».Short (implode (lit "num_dec_1")))],
                        Ident («namespace».Short (implode (lit "v4")))]]],
            App Opapp
              [Ident («namespace».Short (implode (lit "spt_dec''"))), Ident («namespace».Short (implode (lit "v4")))]]])

/- HOL4: decodeProg_env_34 = write «spt_dec» spt_dec_v decodeProg_env_33 -/
def decodeProg_env_34 : sem_env v := write (implode (lit "spt_dec")) spt_dec_v decodeProg_env_33

/- HOL4: namespace_dec'_list_v =
  Recclosure (merge_env decodeProg_env_34 (merge_env inferProg_env_104 init_env))
    [(«namespace_dec'»,«v7»,
      Fun «v8»
        (Fun «v9»
           (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
              (Con NONE
                 [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                    [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]; Var (Short «v9»)])
              (Let (SOME «v6»)
                 (App Opapp
                    [App Opapp
                       [Var (Short «list_dec_1»);
                        App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «mlstring_dec»)]; Var (Short «v8»)]];
                     Var (Short «v9»)])
                 (Mat (Var (Short «v6»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      Let (SOME «v3»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «namespace_dec'_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE
                               [Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Var (Short «v5»); Var (Short «v2»)];
                                Var (Short «v1»)])]))])))));
     («namespace_dec'_list»,«v12»,
      Fun «v13»
        (Fun «v14»
           (Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                  (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v10»)])
                  (If (App (Test Equal IntT) [Var (Short «v12»); Lit (IntLit 0)])
                     (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)])
                     (Let (SOME «v9») (App Opapp [Var (Short «mlstring_dec»); Var (Short «v10»)])
                        (Mat (Var (Short «v9»))
                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                             Let (SOME «v6»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «namespace_dec'»);
                                         Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                   Var (Short «v7»)])
                               (Mat (Var (Short «v6»))
                                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                    Let (SOME «v3»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «namespace_dec'_list»);
                                                Let (SOME «k»)
                                                  (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                     (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                          Var (Short «v4»)])
                                      (Mat (Var (Short «v3»))
                                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                           Con NONE
                                             [Con (SOME (Short «::»))
                                                [Con NONE [Var (Short «v8»); Var (Short «v5»)]; Var (Short «v2»)];
                                              Var (Short «v1»)])]))]))]))))])))] «namespace_dec'_list» -/
def namespace_dec'_list_v : v :=
  Recclosure (merge_env decodeProg_env_34 (merge_env inferProg_env_104 init_env))
    [(implode (lit "namespace_dec'"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
              (Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Ident («namespace».Short (implode (lit "v9")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dec_1"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "mlstring_dec")))],
                            Ident («namespace».Short (implode (lit "v8")))]],
                    Ident («namespace».Short (implode (lit "v9")))])
                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Let (some (implode (lit "v3")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Bind_1")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))]))))),
      (implode (lit "namespace_dec'_list"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v14")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v10")))])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 0))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v14")))])
                      (Let (some (implode (lit "v9")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "mlstring_dec"))),
                            Ident («namespace».Short (implode (lit "v10")))])
                        (Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                              Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "namespace_dec'"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Let (some (implode (lit "v3")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v4")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                          Ident («namespace».Short (implode (lit "v5")))],
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Ident («namespace».Short (implode (lit "v1")))])]))]))]))))])))]
    (implode (lit "namespace_dec'_list"))

/- HOL4: namespace_dec'_v =
  Recclosure (merge_env decodeProg_env_34 (merge_env inferProg_env_104 init_env))
    [(«namespace_dec'»,«v7»,
      Fun «v8»
        (Fun «v9»
           (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
              (Con NONE
                 [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                    [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]; Var (Short «v9»)])
              (Let (SOME «v6»)
                 (App Opapp
                    [App Opapp
                       [Var (Short «list_dec_1»);
                        App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «mlstring_dec»)]; Var (Short «v8»)]];
                     Var (Short «v9»)])
                 (Mat (Var (Short «v6»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      Let (SOME «v3»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «namespace_dec'_list»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE
                               [Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Var (Short «v5»); Var (Short «v2»)];
                                Var (Short «v1»)])]))])))));
     («namespace_dec'_list»,«v12»,
      Fun «v13»
        (Fun «v14»
           (Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                  (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v10»)])
                  (If (App (Test Equal IntT) [Var (Short «v12»); Lit (IntLit 0)])
                     (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)])
                     (Let (SOME «v9») (App Opapp [Var (Short «mlstring_dec»); Var (Short «v10»)])
                        (Mat (Var (Short «v9»))
                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                             Let (SOME «v6»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «namespace_dec'»);
                                         Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                   Var (Short «v7»)])
                               (Mat (Var (Short «v6»))
                                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                    Let (SOME «v3»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «namespace_dec'_list»);
                                                Let (SOME «k»)
                                                  (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                     (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                          Var (Short «v4»)])
                                      (Mat (Var (Short «v3»))
                                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                           Con NONE
                                             [Con (SOME (Short «::»))
                                                [Con NONE [Var (Short «v8»); Var (Short «v5»)]; Var (Short «v2»)];
                                              Var (Short «v1»)])]))]))]))))])))] «namespace_dec'» -/
def namespace_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_34 (merge_env inferProg_env_104 init_env))
    [(implode (lit "namespace_dec'"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
              (Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Ident («namespace».Short (implode (lit "v9")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dec_1"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "mlstring_dec")))],
                            Ident («namespace».Short (implode (lit "v8")))]],
                    Ident («namespace».Short (implode (lit "v9")))])
                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Let (some (implode (lit "v3")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Bind_1")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))]))))),
      (implode (lit "namespace_dec'_list"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v14")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v10")))])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 0))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v14")))])
                      (Let (some (implode (lit "v9")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "mlstring_dec"))),
                            Ident («namespace».Short (implode (lit "v10")))])
                        (Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                              Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "namespace_dec'"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Let (some (implode (lit "v3")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v4")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                          Ident («namespace».Short (implode (lit "v5")))],
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Ident («namespace».Short (implode (lit "v1")))])]))]))]))))])))]
    (implode (lit "namespace_dec'"))

/- HOL4: decodeProg_env_35 =
  write «namespace_dec'» namespace_dec'_v (write «namespace_dec'_list» namespace_dec'_list_v decodeProg_env_34) -/
def decodeProg_env_35 : sem_env v :=
  write (implode (lit "namespace_dec'")) namespace_dec'_v
    (write (implode (lit "namespace_dec'_list")) namespace_dec'_list_v decodeProg_env_34)

/- HOL4: namespace_dec_v =
  Closure (merge_env decodeProg_env_35 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],
            Con NONE
              [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                 [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]; Var (Short «v4»)]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «namespace_dec'»); Var (Short «v2»)]; Var (Short «v3»)];
               Var (Short «v1»)])])) -/
def namespace_dec_v : v :=
  Closure (merge_env decodeProg_env_35 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con none
              [Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "namespace_dec'"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: decodeProg_env_36 = write «namespace_dec» namespace_dec_v decodeProg_env_35 -/
def decodeProg_env_36 : sem_env v := write (implode (lit "namespace_dec")) namespace_dec_v decodeProg_env_35

/- HOL4: num_tree_dec'_1_v =
  Recclosure (merge_env decodeProg_env_36 (merge_env inferProg_env_104 init_env))
    [(«num_tree_dec'_1»,«v11»,
      Fun «v12»
        (If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
           (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v12»)])
           (Mat (Var (Short «v12»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v12»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                Mat (Var (Short «v9»))
                  [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v12»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                    Let (SOME «v6»)
                      (App Opapp [App Opapp [Var (Short «num_tree_dec'_1»); Var (Short «v8»)]; Var (Short «v7»)])
                      (Mat (Var (Short «v6»))
                         [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                           Let (SOME «v3»)
                             (App Opapp
                                [App Opapp
                                   [Var (Short «num_tree_dec'_1»);
                                    Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v11»); Lit (IntLit 1)])
                                      (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                         (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v4»)])
                             (Mat (Var (Short «v3»))
                                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                  Con NONE
                                    [Con (SOME (Short «::»))
                                       [Con (SOME (Short «Tree»)) [Var (Short «v10»); Var (Short «v5»)];
                                        Var (Short «v2»)]; Var (Short «v1»)])]))]))])])))] «num_tree_dec'_1» -/
def num_tree_dec'_1_v : v :=
  Recclosure (merge_env decodeProg_env_36 (merge_env inferProg_env_104 init_env))
    [(implode (lit "num_tree_dec'_1"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
            (Con none
              [Con (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v12")))])
            (Mat (Ident («namespace».Short (implode (lit "v12"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v12")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                  Mat (Ident («namespace».Short (implode (lit "v9"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con none
                          [Con (some («namespace».Short (implode (lit "[]")))) [],
                            Ident («namespace».Short (implode (lit "v12")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                        Let (some (implode (lit "v6")))
                          (App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "num_tree_dec'_1"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          (Mat (Ident («namespace».Short (implode (lit "v6"))))
                            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                Let (some (implode (lit "v3")))
                                  (App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "num_tree_dec'_1"))),
                                          Let (some (implode (lit "k")))
                                            (App (Arith ast.Sub IntT)
                                              [Ident («namespace».Short (implode (lit "v11"))),
                                                Lit (IntLit (int_of_num 1))])
                                            (If
                                              (App (Test (Compare Lt) IntT)
                                                [Ident («namespace».Short (implode (lit "k"))),
                                                  Lit (IntLit (int_of_num 0))])
                                              (Lit (IntLit (int_of_num 0)))
                                              (Ident («namespace».Short (implode (lit "k")))))],
                                      Ident («namespace».Short (implode (lit "v4")))])
                                  (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                    [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                        Con none
                                          [Con (some («namespace».Short (implode (lit "::"))))
                                              [Con (some («namespace».Short (implode (lit "Tree"))))
                                                  [Ident («namespace».Short (implode (lit "v10"))),
                                                    Ident («namespace».Short (implode (lit "v5")))],
                                                Ident («namespace».Short (implode (lit "v2")))],
                                            Ident («namespace».Short (implode (lit "v1")))])]))]))])])))]
    (implode (lit "num_tree_dec'_1"))

/- HOL4: decodeProg_env_37 = write «num_tree_dec'_1» num_tree_dec'_1_v decodeProg_env_36 -/
def decodeProg_env_37 : sem_env v :=
  write (implode (lit "num_tree_dec'_1")) num_tree_dec'_1_v decodeProg_env_36

/- HOL4: num_tree_dec_1_v =
  Closure (merge_env decodeProg_env_37 (merge_env inferProg_env_104 init_env)) «v5»
    (Mat (App Opapp [App Opapp [Var (Short «num_tree_dec'_1»); Lit (IntLit 1)]; Var (Short «v5»)])
       [(Pcon NONE [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE [Con (SOME (Short «Tree»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]; Var (Short «v3»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con NONE [Var (Short «v2»); Var (Short «v3»)])])]) -/
def num_tree_dec_1_v : v :=
  Closure (merge_env decodeProg_env_37 (merge_env inferProg_env_104 init_env)) (implode (lit "v5"))
    (Mat
      (App Opapp
        [App Opapp [Ident («namespace».Short (implode (lit "num_tree_dec'_1"))), Lit (IntLit (int_of_num 1))],
          Ident («namespace».Short (implode (lit "v5")))])
      [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [Con (some («namespace».Short (implode (lit "Tree"))))
                      [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []],
                    Ident («namespace».Short (implode (lit "v3")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con none
                  [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v3")))])])])

/- HOL4: decodeProg_env_38 = write «num_tree_dec_1» num_tree_dec_1_v decodeProg_env_37 -/
def decodeProg_env_38 : sem_env v := write (implode (lit "num_tree_dec_1")) num_tree_dec_1_v decodeProg_env_37

/- HOL4: nth_2_v =
  Recclosure (merge_env decodeProg_env_38 (merge_env inferProg_env_104 init_env))
    [(«nth_2»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Tree»)) [Lit (IntLit 0); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             If (App (Test Equal IntT) [Var (Short «v3»); Lit (IntLit 0)]) (Var (Short «v2»))
               (App Opapp
                  [App Opapp
                     [Var (Short «nth_2»);
                      Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v3»); Lit (IntLit 1)])
                        (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                           (Var (Short «k»)))]; Var (Short «v1»)]))]))] «nth_2» -/
def nth_2_v : v :=
  Recclosure (merge_env decodeProg_env_38 (merge_env inferProg_env_104 init_env))
    [(implode (lit "nth_2"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Tree"))))
                  [Lit (IntLit (int_of_num 0)), Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 0))])
                  (Ident («namespace».Short (implode (lit "v2"))))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "nth_2"))),
                          Let (some (implode (lit "k")))
                            (App (Arith ast.Sub IntT)
                              [Ident («namespace».Short (implode (lit "v3"))), Lit (IntLit (int_of_num 1))])
                            (If
                              (App (Test (Compare Lt) IntT)
                                [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                              (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                      Ident («namespace».Short (implode (lit "v1")))]))]))]
    (implode (lit "nth_2"))

/- HOL4: decodeProg_env_39 = write «nth_2» nth_2_v decodeProg_env_38 -/
def decodeProg_env_39 : sem_env v := write (implode (lit "nth_2")) nth_2_v decodeProg_env_38

/- HOL4: int_dec'_1_v =
  Closure (merge_env decodeProg_env_39 (merge_env inferProg_env_104 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «v4»)])])]) -/
def int_dec'_1_v : v :=
  Closure (merge_env decodeProg_env_39 (merge_env inferProg_env_104 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App (Arith ast.Sub IntT)
                  [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v4")))])])])

/- HOL4: decodeProg_env_40 = write «int_dec'_1» int_dec'_1_v decodeProg_env_39 -/
def decodeProg_env_40 : sem_env v := write (implode (lit "int_dec'_1")) int_dec'_1_v decodeProg_env_39

/- HOL4: bool_dec'_v =
  Closure (merge_env decodeProg_env_40 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])]) -/
def bool_dec'_v : v :=
  Closure (merge_env decodeProg_env_40 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])])

/- HOL4: decodeProg_env_41 = write «bool_dec'» bool_dec'_v decodeProg_env_40 -/
def decodeProg_env_41 : sem_env v := write (implode (lit "bool_dec'")) bool_dec'_v decodeProg_env_40

/- HOL4: chr_dec'_1_v =
  Closure (merge_env decodeProg_env_41 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test (Compare Lt) IntT) [Var (Short «v2»); Lit (IntLit 256)])
           (App (FromTo IntT CharT) [Var (Short «v2»)]) (Lit (Char #" ")))]) -/
def chr_dec'_1_v : v :=
  Closure (merge_env decodeProg_env_41 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 256))])
            (App (FromTo IntT CharT) [Ident («namespace».Short (implode (lit "v2")))]) (Lit (ast.Char (CHR 32))))])

/- HOL4: decodeProg_env_42 = write «chr_dec'_1» chr_dec'_1_v decodeProg_env_41 -/
def decodeProg_env_42 : sem_env v := write (implode (lit "chr_dec'_1")) chr_dec'_1_v decodeProg_env_41

/- HOL4: list_dec'_3_v =
  Closure (merge_env decodeProg_env_42 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
            App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «v3»)]; Var (Short «v1»)])])) -/
def list_dec'_3_v : v :=
  Closure (merge_env decodeProg_env_42 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: decodeProg_env_43 = write «list_dec'_3» list_dec'_3_v decodeProg_env_42 -/
def decodeProg_env_43 : sem_env v := write (implode (lit "list_dec'_3")) list_dec'_3_v decodeProg_env_42

/- HOL4: pair_dec'_v =
  Closure (merge_env decodeProg_env_43 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Fun «v5»
          (Mat (Var (Short «v5»))
             [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
               Con NONE
                 [App Opapp
                    [Var (Short «v3»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                  App Opapp
                    [Var (Short «v4»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])]))) -/
def pair_dec'_v : v :=
  Closure (merge_env decodeProg_env_43 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v5"))
        (Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "Tree"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con none
                [App Opapp
                    [Ident («namespace».Short (implode (lit "v3"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "v4"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                          Ident («namespace».Short (implode (lit "v1")))]]])])))

/- HOL4: decodeProg_env_44 = write «pair_dec'» pair_dec'_v decodeProg_env_43 -/
def decodeProg_env_44 : sem_env v := write (implode (lit "pair_dec'")) pair_dec'_v decodeProg_env_43

/- HOL4: option_dec'_v =
  Closure (merge_env decodeProg_env_44 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
            If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Short «None»)) [])
              (Con (SOME (Short «Some»))
                 [App Opapp
                    [Var (Short «v3»); App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]]))])) -/
def option_dec'_v : v :=
  Closure (merge_env decodeProg_env_44 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
              (Con (some («namespace».Short (implode (lit "None")))) [])
              (Con (some («namespace».Short (implode (lit "Some"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "v3"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]]))]))

/- HOL4: decodeProg_env_45 = write «option_dec'» option_dec'_v decodeProg_env_44 -/
def decodeProg_env_45 : sem_env v := write (implode (lit "option_dec'")) option_dec'_v decodeProg_env_44

/- HOL4: backend_common_tra_dec'_v =
  Recclosure (merge_env decodeProg_env_45 (merge_env inferProg_env_104 init_env))
    [(«backend_common_tra_dec'»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
          If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
            (Con (SOME (Long «explorerProg» (Short «Sourceloc»)))
               [App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]];
                App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 2)]; Var (Short «v1»)]];
                App Opapp
                  [Var (Short «num_dec'»);
                   App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 3)]; Var (Short «v1»)]]])
            (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
               (Con (SOME (Long «explorerProg» (Short «Cons»)))
                  [App Opapp
                     [Var (Short «backend_common_tra_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                   App Opapp
                     [Var (Short «num_dec'»);
                      App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
               (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                  (Con (SOME (Long «explorerProg» (Short «Union»)))
                     [App Opapp
                        [Var (Short «backend_common_tra_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]];
                      App Opapp
                        [Var (Short «backend_common_tra_dec'»);
                         App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 1)]; Var (Short «v1»)]]])
                  (Con (SOME (Long «explorerProg» (Short «None_1»))) []))))])] «backend_common_tra_dec'» -/
def backend_common_tra_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_45 (merge_env inferProg_env_104 init_env))
    [(implode (lit "backend_common_tra_dec'"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "Tree"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
                (Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sourceloc")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                            Ident («namespace».Short (implode (lit "v1")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 2))],
                            Ident («namespace».Short (implode (lit "v1")))]],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "num_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 3))],
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
                  (Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v1")))]],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "num_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                              Ident («namespace».Short (implode (lit "v1")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Union")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "backend_common_tra_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                      []))))])]
    (implode (lit "backend_common_tra_dec'"))

/- HOL4: decodeProg_env_46 = write «backend_common_tra_dec'» backend_common_tra_dec'_v decodeProg_env_45 -/
def decodeProg_env_46 : sem_env v :=
  write (implode (lit "backend_common_tra_dec'")) backend_common_tra_dec'_v decodeProg_env_45

/- HOL4: safe_chr_list_v =
  Closure (merge_env decodeProg_env_46 (merge_env inferProg_env_104 init_env)) «v1»
    (App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «safe_chr»)]; Var (Short «v1»)]) -/
def safe_chr_list_v : v :=
  Closure (merge_env decodeProg_env_46 (merge_env inferProg_env_104 init_env)) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
            Ident («namespace».Short (implode (lit "safe_chr")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: decodeProg_env_47 = write «safe_chr_list» safe_chr_list_v decodeProg_env_46 -/
def decodeProg_env_47 : sem_env v := write (implode (lit "safe_chr_list")) safe_chr_list_v decodeProg_env_46

/- HOL4: list_chr_dec'_v =
  Recclosure (merge_env decodeProg_env_47 (merge_env inferProg_env_104 init_env))
    [(«list_chr_dec'»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «chr_dec'_1»); Var (Short «v2»)];
             App Opapp [Var (Short «list_chr_dec'»); Var (Short «v1»)]])])] «list_chr_dec'» -/
def list_chr_dec'_v : v :=
  Recclosure (merge_env decodeProg_env_47 (merge_env inferProg_env_104 init_env))
    [(implode (lit "list_chr_dec'"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "chr_dec'_1"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "list_chr_dec'"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "list_chr_dec'"))

/- HOL4: decodeProg_env_48 = write «list_chr_dec'» list_chr_dec'_v decodeProg_env_47 -/
def decodeProg_env_48 : sem_env v := write (implode (lit "list_chr_dec'")) list_chr_dec'_v decodeProg_env_47

/- HOL4: take_pad_v =
  Recclosure (merge_env decodeProg_env_48 (merge_env inferProg_env_104 init_env))
    [(«take_pad»,«v6»,
      Fun «v7»
        (If (App (Test Equal IntT) [Var (Short «v6»); Lit (IntLit 0)])
           (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v7»)])
           (Let (SOME «v5»)
              (App Opapp
                 [App Opapp
                    [Var (Short «take_pad»);
                     Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v6»); Lit (IntLit 1)])
                       (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                          (Var (Short «k»)))]; App Opapp [Var (Long «List» (Short «tl»)); Var (Short «v7»)]])
              (Mat (Var (Short «v5»))
                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                   Mat (Var (Short «v7»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con NONE [Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v4»)]; Var (Short «v3»)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                       Con NONE [Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v4»)]; Var (Short «v3»)])])]))))]
    «take_pad» -/
def take_pad_v : v :=
  Recclosure (merge_env decodeProg_env_48 (merge_env inferProg_env_104 init_env))
    [(implode (lit "take_pad"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 0))])
            (Con none
              [Con (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v7")))])
            (Let (some (implode (lit "v5")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "take_pad"))),
                      Let (some (implode (lit "k")))
                        (App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v6"))), Lit (IntLit (int_of_num 1))])
                        (If
                          (App (Test (Compare Lt) IntT)
                            [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                          (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                  App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "tl")))),
                      Ident («namespace».Short (implode (lit "v7")))]])
              (Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v7"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v3")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v4")))],
                              Ident («namespace».Short (implode (lit "v3")))])])]))))]
    (implode (lit "take_pad"))

/- HOL4: decodeProg_env_49 = write «take_pad» take_pad_v decodeProg_env_48 -/
def decodeProg_env_49 : sem_env v := write (implode (lit "take_pad")) take_pad_v decodeProg_env_48

/- HOL4: string_dec_v =
  Closure (merge_env decodeProg_env_49 (merge_env inferProg_env_104 init_env)) «v6»
    (Mat (Var (Short «v6»))
       [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
        (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
         Let (SOME «v3») (App Opapp [App Opapp [Var (Short «take_pad»); Var (Short «v5»)]; Var (Short «v4»)])
           (Mat (Var (Short «v3»))
              [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                Con NONE
                  [App Opapp
                     [Var (Long «lexerProg» (Short «implode_1»));
                      App Opapp [Var (Short «safe_chr_list»); Var (Short «v2»)]]; Var (Short «v1»)])]))]) -/
def string_dec_v : v :=
  Closure (merge_env decodeProg_env_49 (merge_env inferProg_env_104 init_env)) (implode (lit "v6"))
    (Mat (Ident («namespace».Short (implode (lit "v6"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con none
            [Con (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
          Let (some (implode (lit "v3")))
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "take_pad"))),
                    Ident («namespace».Short (implode (lit "v5")))],
                Ident («namespace».Short (implode (lit "v4")))])
            (Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con none
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "lexerProg"))
                              («namespace».Short (implode (lit "implode_1")))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "safe_chr_list"))),
                              Ident («namespace».Short (implode (lit "v2")))]],
                      Ident («namespace».Short (implode (lit "v1")))])]))])

/- HOL4: decodeProg_env_50 = write «string_dec» string_dec_v decodeProg_env_49 -/
def decodeProg_env_50 : sem_env v := write (implode (lit "string_dec")) string_dec_v decodeProg_env_49

/- HOL4: source_to_flat_next_indices_dec_v =
  Closure (merge_env decodeProg_env_50 (merge_env inferProg_env_104 init_env)) «v6»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v5»
                (Mat (Var (Short «v5»))
                   [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                     Mat (Var (Short «v3»))
                       [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                         Con (SOME (Long «from_labProg» (Short «Recordtypenext_indices»)))
                           [Var (Short «v4»); Var (Short «v2»); Var (Short «v1»)])])])]; Var (Short «id»)];
        App Opapp
          [App Opapp
             [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)];
              App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «num_dec_1»)]; Var (Short «num_dec_1»)]];
           Var (Short «v6»)]]) -/
def source_to_flat_next_indices_dec_v : v :=
  Closure (merge_env decodeProg_env_50 (merge_env inferProg_env_104 init_env)) (implode (lit "v6"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v5"))
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Recordtypenext_indices")))))
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v1")))])])])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "prod_dec"))),
                    Ident («namespace».Short (implode (lit "num_dec_1")))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "prod_dec"))),
                        Ident («namespace».Short (implode (lit "num_dec_1")))],
                    Ident («namespace».Short (implode (lit "num_dec_1")))]],
            Ident («namespace».Short (implode (lit "v6")))]])

/- HOL4: decodeProg_env_51 = write «source_to_flat_next_indices_dec» source_to_flat_next_indices_dec_v decodeProg_env_50 -/
def decodeProg_env_51 : sem_env v :=
  write (implode (lit "source_to_flat_next_indices_dec")) source_to_flat_next_indices_dec_v decodeProg_env_50

/- HOL4: flat_pattern_config_dec_v =
  Closure (merge_env decodeProg_env_51 (merge_env inferProg_env_104 init_env)) «v2»
    (App Opapp
       [App Opapp
          [App Opapp
             [Var (Short «pair_»);
              Fun «v1» (Con (SOME (Long «from_labProg» (Short «Recordtypeconfig_1»))) [Var (Short «v1»)])];
           Var (Short «id»)]; App Opapp [Var (Short «num_dec_1»); Var (Short «v2»)]]) -/
def flat_pattern_config_dec_v : v :=
  Closure (merge_env decodeProg_env_51 (merge_env inferProg_env_104 init_env)) (implode (lit "v2"))
    (App Opapp
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "pair_"))),
                Fun (implode (lit "v1"))
                  (Con
                    (some
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "Recordtypeconfig_1")))))
                    [Ident («namespace».Short (implode (lit "v1")))])],
            Ident («namespace».Short (implode (lit "id")))],
        App Opapp
          [Ident («namespace».Short (implode (lit "num_dec_1"))), Ident («namespace».Short (implode (lit "v2")))]])

/- HOL4: decodeProg_env_52 = write «flat_pattern_config_dec» flat_pattern_config_dec_v decodeProg_env_51 -/
def decodeProg_env_52 : sem_env v :=
  write (implode (lit "flat_pattern_config_dec")) flat_pattern_config_dec_v decodeProg_env_51

/- HOL4: namespace_dec'_1_v =
  Recclosure (merge_env decodeProg_env_52 (merge_env inferProg_env_104 init_env))
    [(«namespace_dec'_1»,«v7»,
      Fun «v8»
        (Fun «v9»
           (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
              (Con NONE
                 [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                    [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]; Var (Short «v9»)])
              (Let (SOME «v6»)
                 (App Opapp
                    [App Opapp
                       [Var (Short «list_dec_1»);
                        App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «mlstring_dec»)]; Var (Short «v8»)]];
                     Var (Short «v9»)])
                 (Mat (Var (Short «v6»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      Let (SOME «v3»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «namespace_dec'_list_1»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE
                               [Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Var (Short «v5»); Var (Short «v2»)];
                                Var (Short «v1»)])]))])))));
     («namespace_dec'_list_1»,«v12»,
      Fun «v13»
        (Fun «v14»
           (Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                  (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v10»)])
                  (If (App (Test Equal IntT) [Var (Short «v12»); Lit (IntLit 0)])
                     (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)])
                     (Let (SOME «v9») (App Opapp [Var (Short «mlstring_dec»); Var (Short «v10»)])
                        (Mat (Var (Short «v9»))
                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                             Let (SOME «v6»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «namespace_dec'_1»);
                                         Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                   Var (Short «v7»)])
                               (Mat (Var (Short «v6»))
                                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                    Let (SOME «v3»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «namespace_dec'_list_1»);
                                                Let (SOME «k»)
                                                  (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                     (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                          Var (Short «v4»)])
                                      (Mat (Var (Short «v3»))
                                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                           Con NONE
                                             [Con (SOME (Short «::»))
                                                [Con NONE [Var (Short «v8»); Var (Short «v5»)]; Var (Short «v2»)];
                                              Var (Short «v1»)])]))]))]))))])))] «namespace_dec'_1» -/
def namespace_dec'_1_v : v :=
  Recclosure (merge_env decodeProg_env_52 (merge_env inferProg_env_104 init_env))
    [(implode (lit "namespace_dec'_1"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
              (Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Ident («namespace».Short (implode (lit "v9")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dec_1"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "mlstring_dec")))],
                            Ident («namespace».Short (implode (lit "v8")))]],
                    Ident («namespace».Short (implode (lit "v9")))])
                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Let (some (implode (lit "v3")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list_1"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Bind_1")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))]))))),
      (implode (lit "namespace_dec'_list_1"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v14")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v10")))])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 0))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v14")))])
                      (Let (some (implode (lit "v9")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "mlstring_dec"))),
                            Ident («namespace».Short (implode (lit "v10")))])
                        (Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                              Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "namespace_dec'_1"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Let (some (implode (lit "v3")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list_1"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v4")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                          Ident («namespace».Short (implode (lit "v5")))],
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Ident («namespace».Short (implode (lit "v1")))])]))]))]))))])))]
    (implode (lit "namespace_dec'_1"))

/- HOL4: namespace_dec'_list_1_v =
  Recclosure (merge_env decodeProg_env_52 (merge_env inferProg_env_104 init_env))
    [(«namespace_dec'_1»,«v7»,
      Fun «v8»
        (Fun «v9»
           (If (App (Test Equal IntT) [Var (Short «v7»); Lit (IntLit 0)])
              (Con NONE
                 [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                    [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]; Var (Short «v9»)])
              (Let (SOME «v6»)
                 (App Opapp
                    [App Opapp
                       [Var (Short «list_dec_1»);
                        App Opapp [App Opapp [Var (Short «prod_dec»); Var (Short «mlstring_dec»)]; Var (Short «v8»)]];
                     Var (Short «v9»)])
                 (Mat (Var (Short «v6»))
                    [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                      Let (SOME «v3»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [Var (Short «namespace_dec'_list_1»);
                                  Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v7»); Lit (IntLit 1)])
                                    (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                       (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v8»)]; Var (Short «v4»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE
                               [Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Var (Short «v5»); Var (Short «v2»)];
                                Var (Short «v1»)])]))])))));
     («namespace_dec'_list_1»,«v12»,
      Fun «v13»
        (Fun «v14»
           (Mat (Var (Short «v14»))
              [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v11»; Pvar «v10»],
                If (App (Test Equal IntT) [Var (Short «v11»); Lit (IntLit 0)])
                  (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v10»)])
                  (If (App (Test Equal IntT) [Var (Short «v12»); Lit (IntLit 0)])
                     (Con NONE [Con (SOME (Short «[]»)) []; Var (Short «v14»)])
                     (Let (SOME «v9») (App Opapp [Var (Short «mlstring_dec»); Var (Short «v10»)])
                        (Mat (Var (Short «v9»))
                           [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                             Let (SOME «v6»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [Var (Short «namespace_dec'_1»);
                                         Let (SOME «k») (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                           (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                              (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                   Var (Short «v7»)])
                               (Mat (Var (Short «v6»))
                                  [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                    Let (SOME «v3»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «namespace_dec'_list_1»);
                                                Let (SOME «k»)
                                                  (App (Arith Sub IntT) [Var (Short «v12»); Lit (IntLit 1)])
                                                  (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)])
                                                     (Lit (IntLit 0)) (Var (Short «k»)))]; Var (Short «v13»)];
                                          Var (Short «v4»)])
                                      (Mat (Var (Short «v3»))
                                         [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                           Con NONE
                                             [Con (SOME (Short «::»))
                                                [Con NONE [Var (Short «v8»); Var (Short «v5»)]; Var (Short «v2»)];
                                              Var (Short «v1»)])]))]))]))))])))] «namespace_dec'_list_1» -/
def namespace_dec'_list_1_v : v :=
  Recclosure (merge_env decodeProg_env_52 (merge_env inferProg_env_104 init_env))
    [(implode (lit "namespace_dec'_1"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 0))])
              (Con none
                [Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  Ident («namespace».Short (implode (lit "v9")))])
              (Let (some (implode (lit "v6")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "list_dec_1"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "prod_dec"))),
                                Ident («namespace».Short (implode (lit "mlstring_dec")))],
                            Ident («namespace».Short (implode (lit "v8")))]],
                    Ident («namespace».Short (implode (lit "v9")))])
                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                      Let (some (implode (lit "v3")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list_1"))),
                                    Let (some (implode (lit "k")))
                                      (App (Arith ast.Sub IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))), Lit (IntLit (int_of_num 1))])
                                      (If
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "k"))), Lit (IntLit (int_of_num 0))])
                                        (Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
                                Ident («namespace».Short (implode (lit "v8")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Bind_1")))))
                                    [Ident («namespace».Short (implode (lit "v5"))),
                                      Ident («namespace».Short (implode (lit "v2")))],
                                  Ident («namespace».Short (implode (lit "v1")))])]))]))))),
      (implode (lit "namespace_dec'_list_1"), implode (lit "v12"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v14"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Con (some («namespace».Short (implode (lit "[]")))) [],
                      Ident («namespace».Short (implode (lit "v14")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v11"))), Lit (IntLit (int_of_num 0))])
                    (Con none
                      [Con (some («namespace».Short (implode (lit "[]")))) [],
                        Ident («namespace».Short (implode (lit "v10")))])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v12"))), Lit (IntLit (int_of_num 0))])
                      (Con none
                        [Con (some («namespace».Short (implode (lit "[]")))) [],
                          Ident («namespace».Short (implode (lit "v14")))])
                      (Let (some (implode (lit "v9")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "mlstring_dec"))),
                            Ident («namespace».Short (implode (lit "v10")))])
                        (Mat (Ident («namespace».Short (implode (lit "v9"))))
                          [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                              Let (some (implode (lit "v6")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "namespace_dec'_1"))),
                                            Let (some (implode (lit "k")))
                                              (App (Arith ast.Sub IntT)
                                                [Ident («namespace».Short (implode (lit "v12"))),
                                                  Lit (IntLit (int_of_num 1))])
                                              (If
                                                (App (Test (Compare Lt) IntT)
                                                  [Ident («namespace».Short (implode (lit "k"))),
                                                    Lit (IntLit (int_of_num 0))])
                                                (Lit (IntLit (int_of_num 0)))
                                                (Ident («namespace».Short (implode (lit "k")))))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                  [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                      Let (some (implode (lit "v3")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "namespace_dec'_list_1"))),
                                                    Let (some (implode (lit "k")))
                                                      (App (Arith ast.Sub IntT)
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Lit (IntLit (int_of_num 1))])
                                                      (If
                                                        (App (Test (Compare Lt) IntT)
                                                          [Ident («namespace».Short (implode (lit "k"))),
                                                            Lit (IntLit (int_of_num 0))])
                                                        (Lit (IntLit (int_of_num 0)))
                                                        (Ident («namespace».Short (implode (lit "k")))))],
                                                Ident («namespace».Short (implode (lit "v13")))],
                                            Ident («namespace».Short (implode (lit "v4")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                              Con none
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [Con none
                                                        [Ident («namespace».Short (implode (lit "v8"))),
                                                          Ident («namespace».Short (implode (lit "v5")))],
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  Ident («namespace».Short (implode (lit "v1")))])]))]))]))))])))]
    (implode (lit "namespace_dec'_list_1"))

/- HOL4: decodeProg_env_53 =
  write «namespace_dec'_1» namespace_dec'_1_v
    (write «namespace_dec'_list_1» namespace_dec'_list_1_v decodeProg_env_52) -/
def decodeProg_env_53 : sem_env v :=
  write (implode (lit "namespace_dec'_1")) namespace_dec'_1_v
    (write (implode (lit "namespace_dec'_list_1")) namespace_dec'_list_1_v decodeProg_env_52)

/- HOL4: namespace_dec_1_v =
  Closure (merge_env decodeProg_env_53 (merge_env inferProg_env_104 init_env)) «v3»
    (Fun «v4»
       (Mat (Var (Short «v4»))
          [(Pcon (SOME (Short «[]»)) [],
            Con NONE
              [Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                 [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]; Var (Short «v4»)]);
           (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
            App Opapp
              [App Opapp [App Opapp [Var (Short «namespace_dec'_1»); Var (Short «v2»)]; Var (Short «v3»)];
               Var (Short «v1»)])])) -/
def namespace_dec_1_v : v :=
  Closure (merge_env decodeProg_env_53 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat (Ident («namespace».Short (implode (lit "v4"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con none
              [Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                  [Con (some («namespace».Short (implode (lit "[]")))) [],
                    Con (some («namespace».Short (implode (lit "[]")))) []],
                Ident («namespace».Short (implode (lit "v4")))]),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "namespace_dec'_1"))),
                        Ident («namespace».Short (implode (lit "v2")))],
                    Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: decodeProg_env_54 = write «namespace_dec_1» namespace_dec_1_v decodeProg_env_53 -/
def decodeProg_env_54 : sem_env v :=
  write (implode (lit "namespace_dec_1")) namespace_dec_1_v decodeProg_env_53

/- HOL4: word8_dec'_v =
  Closure (merge_env decodeProg_env_54 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],App (FromTo IntT (WordT W8)) [Var (Short «v2»)])]) -/
def word8_dec'_v : v :=
  Closure (merge_env decodeProg_env_54 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          App (FromTo IntT (WordT W8)) [Ident («namespace».Short (implode (lit "v2")))])])

/- HOL4: decodeProg_env_55 = write «word8_dec'» word8_dec'_v decodeProg_env_54 -/
def decodeProg_env_55 : sem_env v := write (implode (lit "word8_dec'")) word8_dec'_v decodeProg_env_54

/- HOL4: ast_lit_dec'_v =
  Closure (merge_env decodeProg_env_55 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «Ast» (Short «Intlit»)))
              [App Opapp
                 [Var (Short «int_dec'_1»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «Ast» (Short «Char»)))
                 [App Opapp
                    [Var (Short «chr_dec'_1»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «Ast» (Short «Strlit»)))
                    [App Opapp
                       [Var (Short «mlstring_dec'»);
                        App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «Ast» (Short «Word8»)))
                       [App Opapp
                          [Var (Short «word8_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «Ast» (Short «Word64»)))
                          [App Opapp
                             [Var (Short «word64_dec'»);
                              App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                       (Con (SOME (Long «Ast» (Short «Float64»)))
                          [App Opapp
                             [Var (Short «word64_dec'»);
                              App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]]))))))]) -/
def ast_lit_dec'_v : v :=
  Closure (merge_env decodeProg_env_55 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "int_dec'_1"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "chr_dec'_1"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "mlstring_dec'"))),
                        App Opapp
                          [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                            Ident («namespace».Short (implode (lit "v1")))]]])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "word8_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v1")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word64_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "word64_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v1")))]]]))))))])

/- HOL4: decodeProg_env_56 = write «ast_lit_dec'» ast_lit_dec'_v decodeProg_env_55 -/
def decodeProg_env_56 : sem_env v := write (implode (lit "ast_lit_dec'")) ast_lit_dec'_v decodeProg_env_55

/- HOL4: ast_div_round_dec'_v =
  Closure (merge_env decodeProg_env_56 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «Ast» (Short «Towardszero»))) []) (Con (SOME (Long «Ast» (Short «Rounddown»))) []))]) -/
def ast_div_round_dec'_v : v :=
  Closure (merge_env decodeProg_env_56 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Towardszero"))))) [])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Rounddown"))))) []))])

/- HOL4: decodeProg_env_57 = write «ast_div_round_dec'» ast_div_round_dec'_v decodeProg_env_56 -/
def decodeProg_env_57 : sem_env v :=
  write (implode (lit "ast_div_round_dec'")) ast_div_round_dec'_v decodeProg_env_56

/- HOL4: ast_shift_dec'_v =
  Closure (merge_env decodeProg_env_57 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Long «Ast» (Short «Lsl»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)]) (Con (SOME (Long «Ast» (Short «Lsr»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)]) (Con (SOME (Long «Ast» (Short «Asr»))) [])
                 (Con (SOME (Long «Ast» (Short «Ror»))) []))))]) -/
def ast_shift_dec'_v : v :=
  Closure (merge_env decodeProg_env_57 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsl"))))) [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lsr"))))) [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asr"))))) [])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ror"))))) []))))])

/- HOL4: decodeProg_env_58 = write «ast_shift_dec'» ast_shift_dec'_v decodeProg_env_57 -/
def decodeProg_env_58 : sem_env v := write (implode (lit "ast_shift_dec'")) ast_shift_dec'_v decodeProg_env_57

/- HOL4: ast_arith_dec'_v =
  Closure (merge_env decodeProg_env_58 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Long «Ast» (Short «Add»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)]) (Con (SOME (Long «Ast» (Short «Sub»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)]) (Con (SOME (Long «Ast» (Short «Mul»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «Ast» (Short «Div_1»)))
                       [App Opapp
                          [Var (Short «ast_div_round_dec'»);
                           App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «Ast» (Short «Mod»)))
                          [App Opapp
                             [Var (Short «ast_div_round_dec'»);
                              App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                       (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 5)])
                          (Con (SOME (Long «Ast» (Short «Neg»))) [])
                          (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 6)])
                             (Con (SOME (Long «Ast» (Short «And»))) [])
                             (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 7)])
                                (Con (SOME (Long «Ast» (Short «Xor»))) [])
                                (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 8)])
                                   (Con (SOME (Long «Ast» (Short «Or»))) [])
                                   (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 9)])
                                      (Con (SOME (Long «Ast» (Short «Not»))) [])
                                      (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 10)])
                                         (Con (SOME (Long «Ast» (Short «Absolute»))) [])
                                         (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 11)])
                                            (Con (SOME (Long «Ast» (Short «Sqrt»))) [])
                                            (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 12)])
                                               (Con (SOME (Long «Ast» (Short «Fma»))) [])
                                               (Con (SOME (Long «Ast» (Short «Shift»)))
                                                  [App Opapp
                                                     [Var (Short «ast_shift_dec'»);
                                                      App Opapp
                                                        [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)];
                                                         Var (Short «v1»)]]]))))))))))))))]) -/
def ast_arith_dec'_v : v :=
  Closure (merge_env decodeProg_env_58 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Add"))))) [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Sub"))))) [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mul"))))) [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Div_1")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "ast_div_round_dec'"))),
                          App Opapp
                            [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                              Ident («namespace».Short (implode (lit "v1")))]]])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mod")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_div_round_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (If
                      (App (Test ast.Equal IntT)
                        [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 5))])
                      (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Neg"))))) [])
                      (If
                        (App (Test ast.Equal IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 6))])
                        (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "And")))))
                          [])
                        (If
                          (App (Test ast.Equal IntT)
                            [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 7))])
                          (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xor")))))
                            [])
                          (If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 8))])
                            (Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Or")))))
                              [])
                            (If
                              (App (Test ast.Equal IntT)
                                [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 9))])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Not")))))
                                [])
                              (If
                                (App (Test ast.Equal IntT)
                                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 10))])
                                (Con
                                  (some
                                    («namespace».Long (implode (lit "Ast"))
                                      («namespace».Short (implode (lit "Absolute")))))
                                  [])
                                (If
                                  (App (Test ast.Equal IntT)
                                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 11))])
                                  (Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Sqrt")))))
                                    [])
                                  (If
                                    (App (Test ast.Equal IntT)
                                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 12))])
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Fma")))))
                                      [])
                                    (Con
                                      (some
                                        («namespace».Long (implode (lit "Ast"))
                                          («namespace».Short (implode (lit "Shift")))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "ast_shift_dec'"))),
                                            App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "nth_2"))),
                                                    Lit (IntLit (int_of_num 0))],
                                                Ident («namespace».Short (implode (lit "v1")))]]]))))))))))))))])

/- HOL4: decodeProg_env_59 = write «ast_arith_dec'» ast_arith_dec'_v decodeProg_env_58 -/
def decodeProg_env_59 : sem_env v := write (implode (lit "ast_arith_dec'")) ast_arith_dec'_v decodeProg_env_58

/- HOL4: ast_word_size_dec'_v =
  Closure (merge_env decodeProg_env_59 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Long «Ast» (Short «W8»))) [])
           (Con (SOME (Long «Ast» (Short «W64»))) []))]) -/
def ast_word_size_dec'_v : v :=
  Closure (merge_env decodeProg_env_59 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W8"))))) [])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "W64"))))) []))])

/- HOL4: decodeProg_env_60 = write «ast_word_size_dec'» ast_word_size_dec'_v decodeProg_env_59 -/
def decodeProg_env_60 : sem_env v :=
  write (implode (lit "ast_word_size_dec'")) ast_word_size_dec'_v decodeProg_env_59

/- HOL4: ast_prim_type_dec'_v =
  Closure (merge_env decodeProg_env_60 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Long «Ast» (Short «Boolt»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)]) (Con (SOME (Long «Ast» (Short «Intt»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)])
                 (Con (SOME (Long «Ast» (Short «Chart»))) [])
                 (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 3)])
                    (Con (SOME (Long «Ast» (Short «Strt»))) [])
                    (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 4)])
                       (Con (SOME (Long «Ast» (Short «Wordt»)))
                          [App Opapp
                             [Var (Short «ast_word_size_dec'»);
                              App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
                       (Con (SOME (Long «Ast» (Short «Float64t»))) []))))))]) -/
def ast_prim_type_dec'_v : v :=
  Closure (merge_env decodeProg_env_60 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Boolt"))))) [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intt"))))) [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Chart"))))) [])
                (If
                  (App (Test ast.Equal IntT)
                    [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 3))])
                  (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strt"))))) [])
                  (If
                    (App (Test ast.Equal IntT)
                      [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 4))])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Wordt")))))
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "ast_word_size_dec'"))),
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64t")))))
                      []))))))])

/- HOL4: decodeProg_env_61 = write «ast_prim_type_dec'» ast_prim_type_dec'_v decodeProg_env_60 -/
def decodeProg_env_61 : sem_env v :=
  write (implode (lit "ast_prim_type_dec'")) ast_prim_type_dec'_v decodeProg_env_60

/- HOL4: ast_opb_dec'_v =
  Closure (merge_env decodeProg_env_61 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Long «Ast» (Short «Lt»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)]) (Con (SOME (Long «Ast» (Short «Gt»))) [])
              (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 2)]) (Con (SOME (Long «Ast» (Short «Leq»))) [])
                 (Con (SOME (Long «Ast» (Short «Geq»))) []))))]) -/
def ast_opb_dec'_v : v :=
  Closure (merge_env decodeProg_env_61 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lt"))))) [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Gt"))))) [])
              (If
                (App (Test ast.Equal IntT)
                  [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 2))])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Leq"))))) [])
                (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Geq"))))) []))))])

/- HOL4: decodeProg_env_62 = write «ast_opb_dec'» ast_opb_dec'_v decodeProg_env_61 -/
def decodeProg_env_62 : sem_env v := write (implode (lit "ast_opb_dec'")) ast_opb_dec'_v decodeProg_env_61

/- HOL4: ast_test_dec'_v =
  Closure (merge_env decodeProg_env_62 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Long «Ast» (Short «Equal_1»))) [])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «Ast» (Short «Compare»)))
                 [App Opapp
                    [Var (Short «ast_opb_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (Con (SOME (Long «Ast» (Short «Altcompare»)))
                 [App Opapp
                    [Var (Short «ast_opb_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])))]) -/
def ast_test_dec'_v : v :=
  Closure (merge_env decodeProg_env_62 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equal_1"))))) [])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Compare")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_opb_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Altcompare")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_opb_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])))])

/- HOL4: decodeProg_env_63 = write «ast_test_dec'» ast_test_dec'_v decodeProg_env_62 -/
def decodeProg_env_63 : sem_env v := write (implode (lit "ast_test_dec'")) ast_test_dec'_v decodeProg_env_62

/- HOL4: ast_thunk_mode_dec'_v =
  Closure (merge_env decodeProg_env_63 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Con (SOME (Long «Ast» (Short «Evaluated»))) [])
           (Con (SOME (Long «Ast» (Short «Notevaluated»))) []))]) -/
def ast_thunk_mode_dec'_v : v :=
  Closure (merge_env decodeProg_env_63 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Evaluated"))))) [])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Notevaluated")))))
              []))])

/- HOL4: decodeProg_env_64 = write «ast_thunk_mode_dec'» ast_thunk_mode_dec'_v decodeProg_env_63 -/
def decodeProg_env_64 : sem_env v :=
  write (implode (lit "ast_thunk_mode_dec'")) ast_thunk_mode_dec'_v decodeProg_env_63

/- HOL4: ast_thunk_op_dec'_v =
  Closure (merge_env decodeProg_env_64 (merge_env inferProg_env_104 init_env)) «v3»
    (Mat (Var (Short «v3»))
       [(Pcon (SOME (Short «Tree»)) [Pvar «v2»; Pvar «v1»],
         If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)])
           (Con (SOME (Long «Ast» (Short «Allocthunk»)))
              [App Opapp
                 [Var (Short «ast_thunk_mode_dec'»);
                  App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
           (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 1)])
              (Con (SOME (Long «Ast» (Short «Updatethunk»)))
                 [App Opapp
                    [Var (Short «ast_thunk_mode_dec'»);
                     App Opapp [App Opapp [Var (Short «nth_2»); Lit (IntLit 0)]; Var (Short «v1»)]]])
              (Con (SOME (Long «Ast» (Short «Forcethunk»))) [])))]) -/
def ast_thunk_op_dec'_v : v :=
  Closure (merge_env decodeProg_env_64 (merge_env inferProg_env_104 init_env)) (implode (lit "v3"))
    (Mat (Ident («namespace».Short (implode (lit "v3"))))
      [(Pcon (some («namespace».Short (implode (lit "Tree")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          If (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 0))])
            (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Allocthunk")))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "ast_thunk_mode_dec'"))),
                    App Opapp
                      [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v1")))]]])
            (If
              (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v2"))), Lit (IntLit (int_of_num 1))])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Updatethunk")))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_thunk_mode_dec'"))),
                      App Opapp
                        [App Opapp [Ident («namespace».Short (implode (lit "nth_2"))), Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v1")))]]])
              (Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Forcethunk")))))
                [])))])

/- HOL4: decodeProg_env_65 = write «ast_thunk_op_dec'» ast_thunk_op_dec'_v decodeProg_env_64 -/
def decodeProg_env_65 : sem_env v :=
  write (implode (lit "ast_thunk_op_dec'")) ast_thunk_op_dec'_v decodeProg_env_64

end decodeProg
