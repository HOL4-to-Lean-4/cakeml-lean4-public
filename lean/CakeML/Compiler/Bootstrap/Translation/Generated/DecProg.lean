import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Compiler.Bootstrap.Translation.DecProg
import CakeML.Compiler.Bootstrap.Translation.X64Prog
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
import CakeML.Compiler.Bootstrap.Translation.Generated.X64Prog3
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace decProg
open HOL
open ast (Andalso App Arith BoolT Compare Con Equality Fun Ident IntLit IntT Leq Let Lit Log Mat Opapp Pcon Pvar StrLit StrT Test arith exp lop op opb pat prim_type test)
open ml_prog (init_env merge_env write)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env v)
open x64Prog (x64Prog_env_71)

/- HOL4: every_exp_v =
  Recclosure (merge_env x64Prog_env_71 init_env)
    [(«every_exp»,«v38»,
      Fun «v39»
        (Mat (Var (Short «v39»))
           [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],
             Log Andalso (App Opapp [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Raise»))) [Var (Short «v1»)]])
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v1»)]));
            (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v4»; Pvar «v3»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Handle»))) [Var (Short «v4»); Var (Short «v3»)]])
                  (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v4»)]))
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v2» (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v2»)])];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v3»)]]));
            (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v5»],
             App Opapp [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Lit»))) [Var (Short «v5»)]]);
            (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v8»; Pvar «v7»],
             Log Andalso
               (App Opapp
                  [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Con»))) [Var (Short «v8»); Var (Short «v7»)]])
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v6» (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v6»)])];
                   Var (Short «v7»)]));
            (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v9»],
             App Opapp [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Ident»))) [Var (Short «v9»)]]);
            (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v11»; Pvar «v10»],
             Log Andalso
               (App Opapp
                  [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Fun»))) [Var (Short «v11»); Var (Short «v10»)]])
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v10»)]));
            (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v14»; Pvar «v13»],
             Log Andalso
               (App Opapp
                  [Var (Short «v38»); Con (SOME (Long «Ast» (Short «App»))) [Var (Short «v14»); Var (Short «v13»)]])
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v12» (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v12»)])];
                   Var (Short «v13»)]));
            (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v38»);
                      Con (SOME (Long «Ast» (Short «Log»))) [Var (Short «v17»); Var (Short «v16»); Var (Short «v15»)]])
                  (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v16»)]))
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v15»)]));
            (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v20»; Pvar «v19»; Pvar «v18»],
             Log Andalso
               (Log Andalso
                  (Log Andalso
                     (App Opapp
                        [Var (Short «v38»);
                         Con (SOME (Long «Ast» (Short «If»))) [Var (Short «v20»); Var (Short «v19»); Var (Short «v18»)]])
                     (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v20»)]))
                  (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v19»)]))
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v18»)]));
            (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v23»; Pvar «v22»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Mat»))) [Var (Short «v23»); Var (Short «v22»)]])
                  (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v23»)]))
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v21» (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v21»)])];
                   App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v22»)]]));
            (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v26»; Pvar «v25»; Pvar «v24»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v38»);
                      Con (SOME (Long «Ast» (Short «Let»))) [Var (Short «v26»); Var (Short «v25»); Var (Short «v24»)]])
                  (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v25»)]))
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v24»)]));
            (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v29»; Pvar «v28»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v38»);
                      Con (SOME (Long «Ast» (Short «Letrec»))) [Var (Short «v29»); Var (Short «v28»)]])
                  (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v28»)]))
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v27» (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v27»)])];
                   App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «map»));
                         App Opapp [App Opapp [Var (Short «o»); Var (Short «snd»)]; Var (Short «snd»)]];
                      Var (Short «v29»)]]));
            (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v31»; Pvar «v30»],
             Log Andalso
               (App Opapp
                  [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Tannot»))) [Var (Short «v31»); Var (Short «v30»)]])
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v31»)]));
            (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v33»; Pvar «v32»],
             Log Andalso
               (App Opapp
                  [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Lannot»))) [Var (Short «v33»); Var (Short «v32»)]])
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v33»)]));
            (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v35»; Pvar «v34»],
             Log Andalso
               (App Opapp
                  [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Open»))) [Var (Short «v35»); Var (Short «v34»)]])
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v34»)]));
            (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v37»; Pvar «v36»],
             Log Andalso
               (App Opapp
                  [Var (Short «v38»); Con (SOME (Long «Ast» (Short «Assert»))) [Var (Short «v37»); Var (Short «v36»)]])
               (App Opapp [App Opapp [Var (Short «every_exp»); Var (Short «v38»)]; Var (Short «v37»)]))]))] «every_exp» -/
def every_exp_v : v :=
  Recclosure (merge_env x64Prog_env_71 init_env)
    [(implode (lit "every_exp"), implode (lit "v38"),
        Fun (implode (lit "v39"))
          (Mat (Ident («namespace».Short (implode (lit "v39"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v1"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                        [Ident («namespace».Short (implode (lit "v1")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v1")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                          [Ident («namespace».Short (implode (lit "v4"))),
                            Ident («namespace».Short (implode (lit "v3")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "every_exp"))),
                            Ident («namespace».Short (implode (lit "v38")))],
                        Ident («namespace».Short (implode (lit "v4")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v2"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "every_exp"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                Ident («namespace».Short (implode (lit "v2")))])],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "snd")))],
                          Ident («namespace».Short (implode (lit "v3")))]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v5"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v38"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                      [Ident («namespace».Short (implode (lit "v5")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                        [Ident («namespace».Short (implode (lit "v8"))),
                          Ident («namespace».Short (implode (lit "v7")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v6"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "every_exp"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                Ident («namespace».Short (implode (lit "v6")))])],
                      Ident («namespace».Short (implode (lit "v7")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Pvar (implode (lit "v9"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v38"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                      [Ident («namespace».Short (implode (lit "v9")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Ident («namespace».Short (implode (lit "v10")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v10")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Ident («namespace».Short (implode (lit "v14"))),
                          Ident («namespace».Short (implode (lit "v13")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v12"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "every_exp"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                Ident («namespace».Short (implode (lit "v12")))])],
                      Ident («namespace».Short (implode (lit "v13")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                          [Ident («namespace».Short (implode (lit "v17"))),
                            Ident («namespace».Short (implode (lit "v16"))),
                            Ident («namespace».Short (implode (lit "v15")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "every_exp"))),
                            Ident («namespace».Short (implode (lit "v38")))],
                        Ident («namespace».Short (implode (lit "v16")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v15")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v20")), Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Log Andalso
                  (Log Andalso
                    (Log Andalso
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "v38"))),
                          Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                            [Ident («namespace».Short (implode (lit "v20"))),
                              Ident («namespace».Short (implode (lit "v19"))),
                              Ident («namespace».Short (implode (lit "v18")))]])
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "every_exp"))),
                              Ident («namespace».Short (implode (lit "v38")))],
                          Ident («namespace».Short (implode (lit "v20")))]))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "every_exp"))),
                            Ident («namespace».Short (implode (lit "v38")))],
                        Ident («namespace».Short (implode (lit "v19")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v18")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                          [Ident («namespace».Short (implode (lit "v23"))),
                            Ident («namespace».Short (implode (lit "v22")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "every_exp"))),
                            Ident («namespace».Short (implode (lit "v38")))],
                        Ident («namespace».Short (implode (lit "v23")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v21"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "every_exp"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                Ident («namespace».Short (implode (lit "v21")))])],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              Ident («namespace».Short (implode (lit "snd")))],
                          Ident («namespace».Short (implode (lit "v22")))]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v26")), Pvar (implode (lit "v25")), Pvar (implode (lit "v24"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                          [Ident («namespace».Short (implode (lit "v26"))),
                            Ident («namespace».Short (implode (lit "v25"))),
                            Ident («namespace».Short (implode (lit "v24")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "every_exp"))),
                            Ident («namespace».Short (implode (lit "v38")))],
                        Ident («namespace».Short (implode (lit "v25")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v24")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v38"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                          [Ident («namespace».Short (implode (lit "v29"))),
                            Ident («namespace».Short (implode (lit "v28")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "every_exp"))),
                            Ident («namespace».Short (implode (lit "v38")))],
                        Ident («namespace».Short (implode (lit "v28")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v27"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "every_exp"))),
                                    Ident («namespace».Short (implode (lit "v38")))],
                                Ident («namespace».Short (implode (lit "v27")))])],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "o"))),
                                      Ident («namespace».Short (implode (lit "snd")))],
                                  Ident («namespace».Short (implode (lit "snd")))]],
                          Ident («namespace».Short (implode (lit "v29")))]])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                        [Ident («namespace».Short (implode (lit "v31"))),
                          Ident («namespace».Short (implode (lit "v30")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v31")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                  [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                        [Ident («namespace».Short (implode (lit "v33"))),
                          Ident («namespace».Short (implode (lit "v32")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v33")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                        [Ident («namespace».Short (implode (lit "v35"))),
                          Ident («namespace».Short (implode (lit "v34")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v34")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v38"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                        [Ident («namespace».Short (implode (lit "v37"))),
                          Ident («namespace».Short (implode (lit "v36")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "every_exp"))),
                          Ident («namespace».Short (implode (lit "v38")))],
                      Ident («namespace».Short (implode (lit "v37")))]))]))]
    (implode (lit "every_exp"))

/- HOL4: decProg_env = write «every_exp» every_exp_v x64Prog_env_71 -/
def decProg_env : sem_env v := write (implode (lit "every_exp")) every_exp_v x64Prog_env_71

/- HOL4: every_dec_v =
  Recclosure (merge_env decProg_env init_env)
    [(«every_dec»,«v25»,
      Fun «v26»
        (Mat (Var (Short «v26»))
           [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
             App Opapp
               [Var (Short «v25»);
                Con (SOME (Long «Ast» (Short «Dlet»))) [Var (Short «v3»); Var (Short «v2»); Var (Short «v1»)]]);
            (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
             App Opapp
               [Var (Short «v25»); Con (SOME (Long «Ast» (Short «Dletrec»))) [Var (Short «v5»); Var (Short «v4»)]]);
            (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
             App Opapp [Var (Short «v25»); Con (SOME (Long «Ast» (Short «Dtype»))) [Var (Short «v7»); Var (Short «v6»)]]);
            (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
             App Opapp
               [Var (Short «v25»);
                Con (SOME (Long «Ast» (Short «Dtabbrev»)))
                  [Var (Short «v11»); Var (Short «v10»); Var (Short «v9»); Var (Short «v8»)]]);
            (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
             App Opapp
               [Var (Short «v25»);
                Con (SOME (Long «Ast» (Short «Dexn»))) [Var (Short «v14»); Var (Short «v13»); Var (Short «v12»)]]);
            (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v17»; Pvar «v16»],
             Log Andalso
               (App Opapp
                  [Var (Short «v25»); Con (SOME (Long «Ast» (Short «Dmod»))) [Var (Short «v17»); Var (Short «v16»)]])
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v15» (App Opapp [App Opapp [Var (Short «every_dec»); Var (Short «v25»)]; Var (Short «v15»)])];
                   Var (Short «v16»)]));
            (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v21»; Pvar «v20»],
             Log Andalso
               (Log Andalso
                  (App Opapp
                     [Var (Short «v25»);
                      Con (SOME (Long «Ast» (Short «Dlocal»))) [Var (Short «v21»); Var (Short «v20»)]])
                  (App Opapp
                     [App Opapp
                        [Var (Long «List» (Short «all»));
                         Fun «v18»
                           (App Opapp [App Opapp [Var (Short «every_dec»); Var (Short «v25»)]; Var (Short «v18»)])];
                      Var (Short «v21»)]))
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «all»));
                      Fun «v19» (App Opapp [App Opapp [Var (Short «every_dec»); Var (Short «v25»)]; Var (Short «v19»)])];
                   Var (Short «v20»)]));
            (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v22»],
             App Opapp [Var (Short «v25»); Con (SOME (Long «Ast» (Short «Denv»))) [Var (Short «v22»)]]);
            (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v24»; Pvar «v23»],
             App Opapp
               [Var (Short «v25»); Con (SOME (Long «Ast» (Short «Dopen»))) [Var (Short «v24»); Var (Short «v23»)]])]))]
    «every_dec» -/
def every_dec_v : v :=
  Recclosure (merge_env decProg_env init_env)
    [(implode (lit "every_dec"), implode (lit "v25"),
        Fun (implode (lit "v26"))
          (Mat (Ident («namespace».Short (implode (lit "v26"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v25"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                      [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                        Ident («namespace».Short (implode (lit "v1")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v25"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                      [Ident («namespace».Short (implode (lit "v5"))),
                        Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v25"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                      [Ident («namespace».Short (implode (lit "v7"))),
                        Ident («namespace».Short (implode (lit "v6")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                  [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                    Pvar (implode (lit "v8"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v25"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                      [Ident («namespace».Short (implode (lit "v11"))), Ident («namespace».Short (implode (lit "v10"))),
                        Ident («namespace».Short (implode (lit "v9"))),
                        Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                  [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v25"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                      [Ident («namespace».Short (implode (lit "v14"))), Ident («namespace».Short (implode (lit "v13"))),
                        Ident («namespace».Short (implode (lit "v12")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                  [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                Log Andalso
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "v25"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                        [Ident («namespace».Short (implode (lit "v17"))),
                          Ident («namespace».Short (implode (lit "v16")))]])
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v15"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "every_dec"))),
                                    Ident («namespace».Short (implode (lit "v25")))],
                                Ident («namespace».Short (implode (lit "v15")))])],
                      Ident («namespace».Short (implode (lit "v16")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                  [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                Log Andalso
                  (Log Andalso
                    (App Opapp
                      [Ident («namespace».Short (implode (lit "v25"))),
                        Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                          [Ident («namespace».Short (implode (lit "v21"))),
                            Ident («namespace».Short (implode (lit "v20")))]])
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                            Fun (implode (lit "v18"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "every_dec"))),
                                      Ident («namespace».Short (implode (lit "v25")))],
                                  Ident («namespace».Short (implode (lit "v18")))])],
                        Ident («namespace».Short (implode (lit "v21")))]))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                          Fun (implode (lit "v19"))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "every_dec"))),
                                    Ident («namespace».Short (implode (lit "v25")))],
                                Ident («namespace».Short (implode (lit "v19")))])],
                      Ident («namespace».Short (implode (lit "v20")))])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                  [Pvar (implode (lit "v22"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v25"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                      [Ident («namespace».Short (implode (lit "v22")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                  [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "v25"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                      [Ident («namespace».Short (implode (lit "v24"))),
                        Ident («namespace».Short (implode (lit "v23")))]])]))]
    (implode (lit "every_dec"))

/- HOL4: decProg_env_0 = write «every_dec» every_dec_v decProg_env -/
def decProg_env_0 : sem_env v := write (implode (lit "every_dec")) every_dec_v decProg_env

/- HOL4: id_to_n_v =
  Recclosure (merge_env decProg_env_0 init_env)
    [(«id_to_n»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],Var (Short «v1»));
         (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v3»; Pvar «v2»],
          App Opapp [Var (Short «id_to_n»); Var (Short «v2»)])])] «id_to_n» -/
def id_to_n_v : v :=
  Recclosure (merge_env decProg_env_0 init_env)
    [(implode (lit "id_to_n"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                [Pvar (implode (lit "v1"))],
              Ident («namespace».Short (implode (lit "v1")))),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "id_to_n"))),
                  Ident («namespace».Short (implode (lit "v2")))])])]
    (implode (lit "id_to_n"))

/- HOL4: decProg_env_1 = write «id_to_n» id_to_n_v decProg_env_0 -/
def decProg_env_1 : sem_env v := write (implode (lit "id_to_n")) id_to_n_v decProg_env_0

/- HOL4: safe_exp_v =
  Closure (merge_env decProg_env_1 init_env) «v25_x_»
    (App Opapp
       [App Opapp
          [Var (Short «every_exp»);
           Fun «v24»
             (Mat (Var (Short «v24»))
                [(Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v10»; Pvar «v9»],
                  Mat (Var (Short «v10»))
                    [(Pcon (SOME (Short «None»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                     (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                      Let (SOME «v7») (App Opapp [Var (Short «id_to_n»); Var (Short «v8»)])
                        (Log Andalso
                           (Log Andalso
                              (Log Andalso
                                 (Log Andalso
                                    (Log Andalso
                                       (Log Andalso
                                          (App (Arith Not BoolT)
                                             [App (Test Equal StrT) [Var (Short «v7»); Lit (StrLit «Tyapp»)]])
                                          (App (Arith Not BoolT)
                                             [App (Test Equal StrT) [Var (Short «v7»); Lit (StrLit «Tyvar»)]]))
                                       (App (Arith Not BoolT)
                                          [App (Test Equal StrT) [Var (Short «v7»); Lit (StrLit «Abs»)]]))
                                    (App (Arith Not BoolT)
                                       [App (Test Equal StrT) [Var (Short «v7»); Lit (StrLit «Comb»)]]))
                                 (App (Arith Not BoolT) [App (Test Equal StrT) [Var (Short «v7»); Lit (StrLit «Const»)]]))
                              (App (Arith Not BoolT) [App (Test Equal StrT) [Var (Short «v7»); Lit (StrLit «Var»)]]))
                           (App (Arith Not BoolT) [App (Test Equal StrT) [Var (Short «v7»); Lit (StrLit «Sequent»)]])))]);
                 (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v19»; Pvar «v18»],
                  App (Arith Not BoolT)
                    [App Equality [Var (Short «v19»); Con (SOME (Long «Ast» (Short «Ffi»))) [Lit (StrLit «kernel_ffi»)]]]);
                 (Pvar «v23»,App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]; Var (Short «v25_x_»)]) -/
def safe_exp_v : v :=
  Closure (merge_env decProg_env_1 init_env) (implode (lit "v25_x_"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "every_exp"))),
            Fun (implode (lit "v24"))
              (Mat (Ident («namespace».Short (implode (lit "v24"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                          App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                          Let (some (implode (lit "v7")))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "id_to_n"))),
                                Ident («namespace».Short (implode (lit "v8")))])
                            (Log Andalso
                              (Log Andalso
                                (Log Andalso
                                  (Log Andalso
                                    (Log Andalso
                                      (Log Andalso
                                        (App (Arith ast.Not BoolT)
                                          [App (Test ast.Equal StrT)
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Lit (StrLit (implode (lit "Tyapp")))]])
                                        (App (Arith ast.Not BoolT)
                                          [App (Test ast.Equal StrT)
                                              [Ident («namespace».Short (implode (lit "v7"))),
                                                Lit (StrLit (implode (lit "Tyvar")))]]))
                                      (App (Arith ast.Not BoolT)
                                        [App (Test ast.Equal StrT)
                                            [Ident («namespace».Short (implode (lit "v7"))),
                                              Lit (StrLit (implode (lit "Abs")))]]))
                                    (App (Arith ast.Not BoolT)
                                      [App (Test ast.Equal StrT)
                                          [Ident («namespace».Short (implode (lit "v7"))),
                                            Lit (StrLit (implode (lit "Comb")))]]))
                                  (App (Arith ast.Not BoolT)
                                    [App (Test ast.Equal StrT)
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Lit (StrLit (implode (lit "Const")))]]))
                                (App (Arith ast.Not BoolT)
                                  [App (Test ast.Equal StrT)
                                      [Ident («namespace».Short (implode (lit "v7"))),
                                        Lit (StrLit (implode (lit "Var")))]]))
                              (App (Arith ast.Not BoolT)
                                [App (Test ast.Equal StrT)
                                    [Ident («namespace».Short (implode (lit "v7"))),
                                      Lit (StrLit (implode (lit "Sequent")))]])))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                      [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                    App (Arith ast.Not BoolT)
                      [App Equality
                          [Ident («namespace».Short (implode (lit "v19"))),
                            Con
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ffi")))))
                              [Lit (StrLit (implode (lit "kernel_ffi")))]]]),
                  (Pvar (implode (lit "v23")),
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])],
        Ident («namespace».Short (implode (lit "v25_x_")))])

/- HOL4: decProg_env_2 = write «safe_exp» safe_exp_v decProg_env_1 -/
def decProg_env_2 : sem_env v := write (implode (lit "safe_exp")) safe_exp_v decProg_env_1

/- HOL4: safe_dec_v =
  Closure (merge_env decProg_env_2 init_env) «v23_x_»
    (App Opapp
       [App Opapp
          [Var (Short «every_dec»);
           Fun «v22»
             (Mat (Var (Short «v22»))
                [(Pcon (SOME (Long «Ast» (Short «Dlet»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
                  App Opapp [Var (Short «safe_exp»); Var (Short «v1»)]);
                 (Pcon (SOME (Long «Ast» (Short «Dletrec»))) [Pvar «v5»; Pvar «v4»],
                  App Opapp
                    [App Opapp [Var (Long «List» (Short «all»)); Var (Short «safe_exp»)];
                     App Opapp
                       [App Opapp
                          [Var (Long «List» (Short «map»));
                           App Opapp [App Opapp [Var (Short «o»); Var (Short «snd»)]; Var (Short «snd»)]];
                        Var (Short «v4»)]]);
                 (Pcon (SOME (Long «Ast» (Short «Dtype»))) [Pvar «v7»; Pvar «v6»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «Ast» (Short «Dtabbrev»))) [Pvar «v11»; Pvar «v10»; Pvar «v9»; Pvar «v8»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «Ast» (Short «Dexn»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «Ast» (Short «Dmod»))) [Pvar «v16»; Pvar «v15»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «Ast» (Short «Dlocal»))) [Pvar «v18»; Pvar «v17»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «Ast» (Short «Denv»))) [Pvar «v19»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
                 (Pcon (SOME (Long «Ast» (Short «Dopen»))) [Pvar «v21»; Pvar «v20»],
                  App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])])]; Var (Short «v23_x_»)]) -/
def safe_dec_v : v :=
  Closure (merge_env decProg_env_2 init_env) (implode (lit "v23_x_"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Short (implode (lit "every_dec"))),
            Fun (implode (lit "v22"))
              (Mat (Ident («namespace».Short (implode (lit "v22"))))
                [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlet")))))
                      [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [Ident («namespace».Short (implode (lit "safe_exp"))),
                        Ident («namespace».Short (implode (lit "v1")))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dletrec")))))
                      [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
                            Ident («namespace».Short (implode (lit "safe_exp")))],
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "o"))),
                                        Ident («namespace».Short (implode (lit "snd")))],
                                    Ident («namespace».Short (implode (lit "snd")))]],
                            Ident («namespace».Short (implode (lit "v4")))]]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtype")))))
                      [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dtabbrev")))))
                      [Pvar (implode (lit "v11")), Pvar (implode (lit "v10")), Pvar (implode (lit "v9")),
                        Pvar (implode (lit "v8"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dexn")))))
                      [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dmod")))))
                      [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dlocal")))))
                      [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Denv")))))
                      [Pvar (implode (lit "v19"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))]),
                  (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Dopen")))))
                      [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                    App (Test (Compare Leq) IntT) [Lit (IntLit (int_of_num 0)), Lit (IntLit (int_of_num 0))])])],
        Ident («namespace».Short (implode (lit "v23_x_")))])

/- HOL4: decProg_env_3 = write «safe_dec» safe_dec_v decProg_env_2 -/
def decProg_env_3 : sem_env v := write (implode (lit "safe_dec")) safe_dec_v decProg_env_2

/- HOL4: decs_allowed_v =
  Closure (merge_env decProg_env_3 init_env) «v1»
    (App Opapp [App Opapp [Var (Long «List» (Short «all»)); Var (Short «safe_dec»)]; Var (Short «v1»)]) -/
def decs_allowed_v : v :=
  Closure (merge_env decProg_env_3 init_env) (implode (lit "v1"))
    (App Opapp
      [App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "all")))),
            Ident («namespace».Short (implode (lit "safe_dec")))],
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: decProg_env_4 = write «decs_allowed» decs_allowed_v decProg_env_3 -/
def decProg_env_4 : sem_env v := write (implode (lit "decs_allowed")) decs_allowed_v decProg_env_3

end decProg
