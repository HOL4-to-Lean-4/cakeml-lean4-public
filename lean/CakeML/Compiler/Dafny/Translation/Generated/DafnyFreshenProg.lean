import CakeML.Basis.ListProgSaved
import CakeML.Basis.Pure.Mlstring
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
import CakeML.Compiler.Dafny.Translation.Generated.DafnyToCakemlProg
noncomputable section
open Classical
set_option linter.unusedVariables false

namespace dafny_freshenProg
open HOL
open ast (App Arith Con Fun Ident IntLit IntT Let Lit Mat Opapp Pcon Pvar StrLit arith exp op pat prim_type)
open dafny_to_cakemlProg (dafny_to_cakemlProg_env_46)
open ml_prog (init_env merge_env write)
open mlstring (implode mlstring)
open semanticPrimitives (Closure Recclosure sem_env v)

/- HOL4: lookup_1_v =
  Closure (merge_env dafny_to_cakemlProg_env_46 init_env) «v2»
    (Fun «v3»
       (Mat (App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v2»)]; Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],Lit (StrLit «v»));
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            App Opapp
              [App Opapp [Var (Long «String» (Short «strcat»)); Lit (StrLit «v»)];
               App Opapp [Var (Long «Int» (Short «toString»)); Var (Short «v1»)]])])) -/
def lookup_1_v : v :=
  Closure (merge_env dafny_to_cakemlProg_env_46 init_env) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [], Lit (StrLit (implode (lit "v")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            App Opapp
              [App Opapp
                  [Ident («namespace».Long (implode (lit "String")) («namespace».Short (implode (lit "strcat")))),
                    Lit (StrLit (implode (lit "v")))],
                App Opapp
                  [Ident («namespace».Long (implode (lit "Int")) («namespace».Short (implode (lit "toString")))),
                    Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: dafny_freshenProg_env = write «lookup_1» lookup_1_v dafny_to_cakemlProg_env_46 -/
def dafny_freshenProg_env : sem_env v :=
  write (implode (lit "lookup_1")) lookup_1_v dafny_to_cakemlProg_env_46

/- HOL4: add_fresh_v =
  Closure (merge_env dafny_freshenProg_env init_env) «v2»
    (Fun «v1»
       (Fun «v3»
          (Tuple
             [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)];
              Con (SOME (Short «::»)) [Tuple [Var (Short «v3»); Var (Short «v1»)]; Var (Short «v2»)]]))) -/
def add_fresh_v : v :=
  Closure (merge_env dafny_freshenProg_env init_env) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Fun (implode (lit "v3"))
        (Con none
          [App (Arith ast.Add IntT) [Ident («namespace».Short (implode (lit "v1"))), Lit (IntLit (int_of_num 1))],
            Con (some («namespace».Short (implode (lit "::"))))
              [Con none
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))],
                Ident («namespace».Short (implode (lit "v2")))]])))

/- HOL4: dafny_freshenProg_env_0 = write «add_fresh» add_fresh_v dafny_freshenProg_env -/
def dafny_freshenProg_env_0 : sem_env v := write (implode (lit "add_fresh")) add_fresh_v dafny_freshenProg_env

/- HOL4: map_add_fresh_v =
  Recclosure (merge_env dafny_freshenProg_env_0 init_env)
    [(«map_add_fresh»,«v7»,
      Fun «v6»
        (Fun «v8»
           (Mat (Var (Short «v8»))
              [(Pcon (SOME (Short «[]»)) [],Tuple [Var (Short «v6»); Var (Short «v7»)]);
               (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
                Let (SOME «v3»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «add_fresh»); Var (Short «v7»)]; Var (Short «v6»)];
                      Var (Short «v5»)])
                  (Mat (Var (Short «v3»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       App Opapp
                         [App Opapp [App Opapp [Var (Short «map_add_fresh»); Var (Short «v1»)]; Var (Short «v2»)];
                          Var (Short «v4»)])]))])))] «map_add_fresh» -/
def map_add_fresh_v : v :=
  Recclosure (merge_env dafny_freshenProg_env_0 init_env)
    [(implode (lit "map_add_fresh"), implode (lit "v7"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v8"))
            (Mat (Ident («namespace».Short (implode (lit "v8"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con none
                    [Ident («namespace».Short (implode (lit "v6"))), Ident («namespace».Short (implode (lit "v7")))]),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Let (some (implode (lit "v3")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "add_fresh"))),
                                Ident («namespace».Short (implode (lit "v7")))],
                            Ident («namespace».Short (implode (lit "v6")))],
                        Ident («namespace».Short (implode (lit "v5")))])
                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "map_add_fresh"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  Ident («namespace».Short (implode (lit "v2")))],
                              Ident («namespace».Short (implode (lit "v4")))])]))])))]
    (implode (lit "map_add_fresh"))

/- HOL4: dafny_freshenProg_env_1 = write «map_add_fresh» map_add_fresh_v dafny_freshenProg_env_0 -/
def dafny_freshenProg_env_1 : sem_env v :=
  write (implode (lit "map_add_fresh")) map_add_fresh_v dafny_freshenProg_env_0

/- HOL4: freshen_exp_v =
  Recclosure (merge_env dafny_freshenProg_env_1 init_env)
    [(«freshen_exp»,«v103»,
      Fun «v99»
        (Fun «v100»
           (Fun «v101»
              (Fun «v102»
                 (Mat (Var (Short «v102»))
                    [(Pcon (SOME (Short «Lit»)) [Pvar «v1»],
                      Tuple [Var (Short «v101»); Con (SOME (Short «Lit»)) [Var (Short «v1»)]]);
                     (Pcon (SOME (Short «Var»)) [Pvar «v2»],
                      Tuple
                        [Var (Short «v101»);
                         Con (SOME (Short «Var»))
                           [App Opapp [App Opapp [Var (Short «lookup_1»); Var (Short «v103»)]; Var (Short «v2»)]]]);
                     (Pcon (SOME (Short «Exp_if»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                      Let (SOME «v11»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v14»)])
                        (Mat (Var (Short «v11»))
                           [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                             Let (SOME «v8»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v10»)];
                                   Var (Short «v13»)])
                               (Mat (Var (Short «v8»))
                                  [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                    Let (SOME «v5»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                                   Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v7»)];
                                          Var (Short «v12»)])
                                      (Mat (Var (Short «v5»))
                                         [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                           Tuple
                                             [Var (Short «v4»);
                                              Con (SOME (Short «Exp_if»))
                                                [Var (Short «v9»); Var (Short «v6»); Var (Short «v3»)]])]))]))]));
                     (Pcon (SOME (Short «Unop»)) [Pvar «v19»; Pvar «v18»],
                      Let (SOME «v17»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v18»)])
                        (Mat (Var (Short «v17»))
                           [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                             Tuple [Var (Short «v16»); Con (SOME (Short «Unop»)) [Var (Short «v19»); Var (Short «v15»)]])]));
                     (Pcon (SOME (Short «Binop»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»],
                      Let (SOME «v25»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v27»)])
                        (Mat (Var (Short «v25»))
                           [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                             Let (SOME «v22»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v24»)];
                                   Var (Short «v26»)])
                               (Mat (Var (Short «v22»))
                                  [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                    Tuple
                                      [Var (Short «v21»);
                                       Con (SOME (Short «Binop»))
                                         [Var (Short «v28»); Var (Short «v23»); Var (Short «v20»)]])]))]));
                     (Pcon (SOME (Short «Arrlen»)) [Pvar «v32»],
                      Let (SOME «v31»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v32»)])
                        (Mat (Var (Short «v31»))
                           [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                             Tuple [Var (Short «v30»); Con (SOME (Short «Arrlen»)) [Var (Short «v29»)]])]));
                     (Pcon (SOME (Short «Arrsel»)) [Pvar «v40»; Pvar «v39»],
                      Let (SOME «v38»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v40»)])
                        (Mat (Var (Short «v38»))
                           [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                             Let (SOME «v35»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v37»)];
                                   Var (Short «v39»)])
                               (Mat (Var (Short «v35»))
                                  [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                    Tuple
                                      [Var (Short «v34»);
                                       Con (SOME (Short «Arrsel»)) [Var (Short «v36»); Var (Short «v33»)]])]))]));
                     (Pcon (SOME (Short «Funcall»)) [Pvar «v45»; Pvar «v44»],
                      Let (SOME «v43»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exps»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v44»)])
                        (Mat (Var (Short «v43»))
                           [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                             Tuple
                               [Var (Short «v42»); Con (SOME (Short «Funcall»)) [Var (Short «v45»); Var (Short «v41»)]])]));
                     (Pcon (SOME (Short «Forall»)) [Pvar «v55»; Pvar «v54»],
                      Mat (Var (Short «v55»))
                        [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                          Let (SOME «v51»)
                            (App Opapp
                               [App Opapp [App Opapp [Var (Short «add_fresh»); Var (Short «v103»)]; Var (Short «v101»)];
                                Var (Short «v53»)])
                            (Mat (Var (Short «v51»))
                               [(Pcon NONE [Pvar «v50»; Pvar «v49»],
                                 Let (SOME «v48»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «freshen_exp»); Var (Short «v49»)];
                                                Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v50»)];
                                       Var (Short «v54»)])
                                   (Mat (Var (Short «v48»))
                                      [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                        Tuple
                                          [Var (Short «v47»);
                                           Con (SOME (Short «Forall»))
                                             [Tuple
                                                [App Opapp
                                                   [App Opapp [Var (Short «lookup_1»); Var (Short «v49»)];
                                                    Var (Short «v53»)]; Var (Short «v52»)]; Var (Short «v46»)]])]))]))]);
                     (Pcon (SOME (Short «Old»)) [Pvar «v59»],
                      Let (SOME «v58»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v99»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v59»)])
                        (Mat (Var (Short «v58»))
                           [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                             Tuple [Var (Short «v57»); Con (SOME (Short «Old»)) [Var (Short «v56»)]])]));
                     (Pcon (SOME (Short «Oldheap»)) [Pvar «v63»],
                      Let (SOME «v62»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v63»)])
                        (Mat (Var (Short «v62»))
                           [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                             Tuple [Var (Short «v61»); Con (SOME (Short «Oldheap»)) [Var (Short «v60»)]])]));
                     (Pcon (SOME (Short «Let»)) [Pvar «v78»; Pvar «v77»],
                      Let (SOME «v76») (App Opapp [Var (Long «List» (Short «unzip»)); Var (Short «v78»)])
                        (Mat (Var (Short «v76»))
                           [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                             Let (SOME «v73»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exps»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v101»)];
                                   Var (Short «v74»)])
                               (Mat (Var (Short «v73»))
                                  [(Pcon NONE [Pvar «v72»; Pvar «v71»],
                                    Let (SOME «v70»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «map_add_fresh»); Var (Short «v103»)];
                                             Var (Short «v72»)]; Var (Short «v75»)])
                                      (Mat (Var (Short «v70»))
                                         [(Pcon NONE [Pvar «v69»; Pvar «v68»],
                                           Let (SOME «v67»)
                                             (App Opapp
                                                [App Opapp
                                                   [Var (Long «List» (Short «map»));
                                                    App Opapp [Var (Short «lookup_1»); Var (Short «v68»)]];
                                                 Var (Short «v75»)])
                                             (Let (SOME «v66»)
                                                (App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp [Var (Short «freshen_exp»); Var (Short «v68»)];
                                                             Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v69»)];
                                                    Var (Short «v77»)])
                                                (Mat (Var (Short «v66»))
                                                   [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                                                     Tuple
                                                       [Var (Short «v65»);
                                                        Con (SOME (Short «Let»))
                                                          [App Opapp
                                                             [Var (Long «List» (Short «zip»));
                                                              Tuple [Var (Short «v67»); Var (Short «v71»)]];
                                                           Var (Short «v64»)]])])))]))]))]));
                     (Pcon (SOME (Short «Forallheap»)) [Pvar «v86»; Pvar «v85»],
                      Let (SOME «v84»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exps»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v86»)])
                        (Mat (Var (Short «v84»))
                           [(Pcon NONE [Pvar «v83»; Pvar «v82»],
                             Let (SOME «v81»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v83»)];
                                   Var (Short «v85»)])
                               (Mat (Var (Short «v81»))
                                  [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                                    Tuple
                                      [Var (Short «v80»);
                                       Con (SOME (Short «Forallheap»)) [Var (Short «v82»); Var (Short «v79»)]])]))]));
                     (Pcon (SOME (Short «Prev»)) [Pvar «v90»],
                      Let (SOME «v89»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v100»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v90»)])
                        (Mat (Var (Short «v89»))
                           [(Pcon NONE [Pvar «v88»; Pvar «v87»],
                             Tuple [Var (Short «v88»); Con (SOME (Short «Prev»)) [Var (Short «v87»)]])]));
                     (Pcon (SOME (Short «Prevheap»)) [Pvar «v94»],
                      Let (SOME «v93»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v94»)])
                        (Mat (Var (Short «v93»))
                           [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                             Tuple [Var (Short «v92»); Con (SOME (Short «Prevheap»)) [Var (Short «v91»)]])]));
                     (Pcon (SOME (Short «Setprev»)) [Pvar «v98»],
                      Let (SOME «v97»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v103»)]; Var (Short «v101»)]; Var (Short «v98»)])
                        (Mat (Var (Short «v97»))
                           [(Pcon NONE [Pvar «v96»; Pvar «v95»],
                             Tuple [Var (Short «v96»); Con (SOME (Short «Setprev»)) [Var (Short «v95»)]])]))])))));
     («freshen_exps»,«v13»,
      Fun «v9»
        (Fun «v10»
           (Fun «v11»
              (Fun «v12»
                 (Mat (Var (Short «v12»))
                    [(Pcon (SOME (Short «[]»)) [],Tuple [Var (Short «v11»); Con (SOME (Short «[]»)) []]);
                     (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                      Let (SOME «v6»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «freshen_exp»); Var (Short «v13»)]; Var (Short «v9»)];
                                  Var (Short «v10»)]; Var (Short «v11»)]; Var (Short «v8»)])
                        (Mat (Var (Short «v6»))
                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                             Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exps»); Var (Short «v13»)]; Var (Short «v9»)];
                                         Var (Short «v10»)]; Var (Short «v5»)]; Var (Short «v7»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Tuple
                                      [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]])]))]))])))))]
    «freshen_exp» -/
def freshen_exp_v : v :=
  Recclosure (merge_env dafny_freshenProg_env_1 init_env)
    [(implode (lit "freshen_exp"), implode (lit "v103"),
        Fun (implode (lit "v99"))
          (Fun (implode (lit "v100"))
            (Fun (implode (lit "v101"))
              (Fun (implode (lit "v102"))
                (Mat (Ident («namespace».Short (implode (lit "v102"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v1"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v101"))),
                          Con (some («namespace».Short (implode (lit "Lit"))))
                            [Ident («namespace».Short (implode (lit "v1")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Var")))) [Pvar (implode (lit "v2"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v101"))),
                          Con (some («namespace».Short (implode (lit "Var"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "lookup_1"))),
                                      Ident («namespace».Short (implode (lit "v103")))],
                                  Ident («namespace».Short (implode (lit "v2")))]]]),
                    (Pcon (some («namespace».Short (implode (lit "Exp_if"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v14")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Let (some (implode (lit "v8")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v13")))])
                                (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                  [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                      Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                            Ident («namespace».Short (implode (lit "v103")))],
                                                        Ident («namespace».Short (implode (lit "v99")))],
                                                    Ident («namespace».Short (implode (lit "v100")))],
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Ident («namespace».Short (implode (lit "v12")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Con (some («namespace».Short (implode (lit "Exp_if"))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v6"))),
                                                      Ident («namespace».Short (implode (lit "v3")))]])]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Unop"))))
                        [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                      Let (some (implode (lit "v17")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v18")))])
                        (Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v16"))),
                                  Con (some («namespace».Short (implode (lit "Unop"))))
                                    [Ident («namespace».Short (implode (lit "v19"))),
                                      Ident («namespace».Short (implode (lit "v15")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Binop"))))
                        [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                      Let (some (implode (lit "v25")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v27")))])
                        (Mat (Ident («namespace».Short (implode (lit "v25"))))
                          [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                              Let (some (implode (lit "v22")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v24")))],
                                    Ident («namespace».Short (implode (lit "v26")))])
                                (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                  [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v21"))),
                                          Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Ident («namespace».Short (implode (lit "v28"))),
                                              Ident («namespace».Short (implode (lit "v23"))),
                                              Ident («namespace».Short (implode (lit "v20")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Arrlen")))) [Pvar (implode (lit "v32"))],
                      Let (some (implode (lit "v31")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v32")))])
                        (Mat (Ident («namespace».Short (implode (lit "v31"))))
                          [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v30"))),
                                  Con (some («namespace».Short (implode (lit "Arrlen"))))
                                    [Ident («namespace».Short (implode (lit "v29")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Arrsel"))))
                        [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                      Let (some (implode (lit "v38")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v40")))])
                        (Mat (Ident («namespace».Short (implode (lit "v38"))))
                          [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                              Let (some (implode (lit "v35")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v37")))],
                                    Ident («namespace».Short (implode (lit "v39")))])
                                (Mat (Ident («namespace».Short (implode (lit "v35"))))
                                  [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v34"))),
                                          Con (some («namespace».Short (implode (lit "Arrsel"))))
                                            [Ident («namespace».Short (implode (lit "v36"))),
                                              Ident («namespace».Short (implode (lit "v33")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Funcall"))))
                        [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                      Let (some (implode (lit "v43")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v44")))])
                        (Mat (Ident («namespace».Short (implode (lit "v43"))))
                          [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v42"))),
                                  Con (some («namespace».Short (implode (lit "Funcall"))))
                                    [Ident («namespace».Short (implode (lit "v45"))),
                                      Ident («namespace».Short (implode (lit "v41")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Forall"))))
                        [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                      Mat (Ident («namespace».Short (implode (lit "v55"))))
                        [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                            Let (some (implode (lit "v51")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "add_fresh"))),
                                          Ident («namespace».Short (implode (lit "v103")))],
                                      Ident («namespace».Short (implode (lit "v101")))],
                                  Ident («namespace».Short (implode (lit "v53")))])
                              (Mat (Ident («namespace».Short (implode (lit "v51"))))
                                [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                    Let (some (implode (lit "v48")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                          Ident («namespace».Short (implode (lit "v49")))],
                                                      Ident («namespace».Short (implode (lit "v99")))],
                                                  Ident («namespace».Short (implode (lit "v100")))],
                                              Ident («namespace».Short (implode (lit "v50")))],
                                          Ident («namespace».Short (implode (lit "v54")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                        [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v47"))),
                                                Con (some («namespace».Short (implode (lit "Forall"))))
                                                  [Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "lookup_1"))),
                                                                Ident («namespace».Short (implode (lit "v49")))],
                                                            Ident («namespace».Short (implode (lit "v53")))],
                                                        Ident («namespace».Short (implode (lit "v52")))],
                                                    Ident («namespace».Short (implode (lit "v46")))]])]))]))]),
                    (Pcon (some («namespace».Short (implode (lit "Old")))) [Pvar (implode (lit "v59"))],
                      Let (some (implode (lit "v58")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v99")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v59")))])
                        (Mat (Ident («namespace».Short (implode (lit "v58"))))
                          [(Pcon none [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v57"))),
                                  Con (some («namespace».Short (implode (lit "Old"))))
                                    [Ident («namespace».Short (implode (lit "v56")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Oldheap")))) [Pvar (implode (lit "v63"))],
                      Let (some (implode (lit "v62")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v63")))])
                        (Mat (Ident («namespace».Short (implode (lit "v62"))))
                          [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v61"))),
                                  Con (some («namespace».Short (implode (lit "Oldheap"))))
                                    [Ident («namespace».Short (implode (lit "v60")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Let"))))
                        [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                      Let (some (implode (lit "v76")))
                        (App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "unzip")))),
                            Ident («namespace».Short (implode (lit "v78")))])
                        (Mat (Ident («namespace».Short (implode (lit "v76"))))
                          [(Pcon none [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                              Let (some (implode (lit "v73")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v101")))],
                                    Ident («namespace».Short (implode (lit "v74")))])
                                (Mat (Ident («namespace».Short (implode (lit "v73"))))
                                  [(Pcon none [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                      Let (some (implode (lit "v70")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "map_add_fresh"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v72")))],
                                            Ident («namespace».Short (implode (lit "v75")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v70"))))
                                          [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                              Let (some (implode (lit "v67")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "lookup_1"))),
                                                            Ident («namespace».Short (implode (lit "v68")))]],
                                                    Ident («namespace».Short (implode (lit "v75")))])
                                                (Let (some (implode (lit "v66")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "freshen_exp"))),
                                                                      Ident («namespace».Short (implode (lit "v68")))],
                                                                  Ident («namespace».Short (implode (lit "v99")))],
                                                              Ident («namespace».Short (implode (lit "v100")))],
                                                          Ident («namespace».Short (implode (lit "v69")))],
                                                      Ident («namespace».Short (implode (lit "v77")))])
                                                  (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v65"))),
                                                            Con (some («namespace».Short (implode (lit "Let"))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "zip")))),
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v67"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v71")))]],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v64")))]])])))]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Forallheap"))))
                        [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                      Let (some (implode (lit "v84")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v86")))])
                        (Mat (Ident («namespace».Short (implode (lit "v84"))))
                          [(Pcon none [Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                              Let (some (implode (lit "v81")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v83")))],
                                    Ident («namespace».Short (implode (lit "v85")))])
                                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                  [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v80"))),
                                          Con (some («namespace».Short (implode (lit "Forallheap"))))
                                            [Ident («namespace».Short (implode (lit "v82"))),
                                              Ident («namespace».Short (implode (lit "v79")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Prev")))) [Pvar (implode (lit "v90"))],
                      Let (some (implode (lit "v89")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v90")))])
                        (Mat (Ident («namespace».Short (implode (lit "v89"))))
                          [(Pcon none [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v88"))),
                                  Con (some («namespace».Short (implode (lit "Prev"))))
                                    [Ident («namespace».Short (implode (lit "v87")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Prevheap")))) [Pvar (implode (lit "v94"))],
                      Let (some (implode (lit "v93")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v94")))])
                        (Mat (Ident («namespace».Short (implode (lit "v93"))))
                          [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v92"))),
                                  Con (some («namespace».Short (implode (lit "Prevheap"))))
                                    [Ident («namespace».Short (implode (lit "v91")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Setprev")))) [Pvar (implode (lit "v98"))],
                      Let (some (implode (lit "v97")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v103")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v98")))])
                        (Mat (Ident («namespace».Short (implode (lit "v97"))))
                          [(Pcon none [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v96"))),
                                  Con (some («namespace».Short (implode (lit "Setprev"))))
                                    [Ident («namespace».Short (implode (lit "v95")))]])]))]))))),
      (implode (lit "freshen_exps"), implode (lit "v13"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v11"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Ident («namespace».Short (implode (lit "v1")))]])]))]))])))))]
    (implode (lit "freshen_exp"))

/- HOL4: freshen_exps_v =
  Recclosure (merge_env dafny_freshenProg_env_1 init_env)
    [(«freshen_exp»,«v103»,
      Fun «v99»
        (Fun «v100»
           (Fun «v101»
              (Fun «v102»
                 (Mat (Var (Short «v102»))
                    [(Pcon (SOME (Short «Lit»)) [Pvar «v1»],
                      Tuple [Var (Short «v101»); Con (SOME (Short «Lit»)) [Var (Short «v1»)]]);
                     (Pcon (SOME (Short «Var»)) [Pvar «v2»],
                      Tuple
                        [Var (Short «v101»);
                         Con (SOME (Short «Var»))
                           [App Opapp [App Opapp [Var (Short «lookup_1»); Var (Short «v103»)]; Var (Short «v2»)]]]);
                     (Pcon (SOME (Short «Exp_if»)) [Pvar «v14»; Pvar «v13»; Pvar «v12»],
                      Let (SOME «v11»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v14»)])
                        (Mat (Var (Short «v11»))
                           [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                             Let (SOME «v8»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v10»)];
                                   Var (Short «v13»)])
                               (Mat (Var (Short «v8»))
                                  [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                                    Let (SOME «v5»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                                   Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v7»)];
                                          Var (Short «v12»)])
                                      (Mat (Var (Short «v5»))
                                         [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                           Tuple
                                             [Var (Short «v4»);
                                              Con (SOME (Short «Exp_if»))
                                                [Var (Short «v9»); Var (Short «v6»); Var (Short «v3»)]])]))]))]));
                     (Pcon (SOME (Short «Unop»)) [Pvar «v19»; Pvar «v18»],
                      Let (SOME «v17»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v18»)])
                        (Mat (Var (Short «v17»))
                           [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                             Tuple [Var (Short «v16»); Con (SOME (Short «Unop»)) [Var (Short «v19»); Var (Short «v15»)]])]));
                     (Pcon (SOME (Short «Binop»)) [Pvar «v28»; Pvar «v27»; Pvar «v26»],
                      Let (SOME «v25»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v27»)])
                        (Mat (Var (Short «v25»))
                           [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                             Let (SOME «v22»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v24»)];
                                   Var (Short «v26»)])
                               (Mat (Var (Short «v22»))
                                  [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                    Tuple
                                      [Var (Short «v21»);
                                       Con (SOME (Short «Binop»))
                                         [Var (Short «v28»); Var (Short «v23»); Var (Short «v20»)]])]))]));
                     (Pcon (SOME (Short «Arrlen»)) [Pvar «v32»],
                      Let (SOME «v31»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v32»)])
                        (Mat (Var (Short «v31»))
                           [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                             Tuple [Var (Short «v30»); Con (SOME (Short «Arrlen»)) [Var (Short «v29»)]])]));
                     (Pcon (SOME (Short «Arrsel»)) [Pvar «v40»; Pvar «v39»],
                      Let (SOME «v38»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v40»)])
                        (Mat (Var (Short «v38»))
                           [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                             Let (SOME «v35»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v37»)];
                                   Var (Short «v39»)])
                               (Mat (Var (Short «v35»))
                                  [(Pcon NONE [Pvar «v34»; Pvar «v33»],
                                    Tuple
                                      [Var (Short «v34»);
                                       Con (SOME (Short «Arrsel»)) [Var (Short «v36»); Var (Short «v33»)]])]))]));
                     (Pcon (SOME (Short «Funcall»)) [Pvar «v45»; Pvar «v44»],
                      Let (SOME «v43»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exps»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v44»)])
                        (Mat (Var (Short «v43»))
                           [(Pcon NONE [Pvar «v42»; Pvar «v41»],
                             Tuple
                               [Var (Short «v42»); Con (SOME (Short «Funcall»)) [Var (Short «v45»); Var (Short «v41»)]])]));
                     (Pcon (SOME (Short «Forall»)) [Pvar «v55»; Pvar «v54»],
                      Mat (Var (Short «v55»))
                        [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                          Let (SOME «v51»)
                            (App Opapp
                               [App Opapp [App Opapp [Var (Short «add_fresh»); Var (Short «v103»)]; Var (Short «v101»)];
                                Var (Short «v53»)])
                            (Mat (Var (Short «v51»))
                               [(Pcon NONE [Pvar «v50»; Pvar «v49»],
                                 Let (SOME «v48»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «freshen_exp»); Var (Short «v49»)];
                                                Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v50»)];
                                       Var (Short «v54»)])
                                   (Mat (Var (Short «v48»))
                                      [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                        Tuple
                                          [Var (Short «v47»);
                                           Con (SOME (Short «Forall»))
                                             [Tuple
                                                [App Opapp
                                                   [App Opapp [Var (Short «lookup_1»); Var (Short «v49»)];
                                                    Var (Short «v53»)]; Var (Short «v52»)]; Var (Short «v46»)]])]))]))]);
                     (Pcon (SOME (Short «Old»)) [Pvar «v59»],
                      Let (SOME «v58»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v99»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v59»)])
                        (Mat (Var (Short «v58»))
                           [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                             Tuple [Var (Short «v57»); Con (SOME (Short «Old»)) [Var (Short «v56»)]])]));
                     (Pcon (SOME (Short «Oldheap»)) [Pvar «v63»],
                      Let (SOME «v62»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v63»)])
                        (Mat (Var (Short «v62»))
                           [(Pcon NONE [Pvar «v61»; Pvar «v60»],
                             Tuple [Var (Short «v61»); Con (SOME (Short «Oldheap»)) [Var (Short «v60»)]])]));
                     (Pcon (SOME (Short «Let»)) [Pvar «v78»; Pvar «v77»],
                      Let (SOME «v76») (App Opapp [Var (Long «List» (Short «unzip»)); Var (Short «v78»)])
                        (Mat (Var (Short «v76»))
                           [(Pcon NONE [Pvar «v75»; Pvar «v74»],
                             Let (SOME «v73»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exps»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v101»)];
                                   Var (Short «v74»)])
                               (Mat (Var (Short «v73»))
                                  [(Pcon NONE [Pvar «v72»; Pvar «v71»],
                                    Let (SOME «v70»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp [Var (Short «map_add_fresh»); Var (Short «v103»)];
                                             Var (Short «v72»)]; Var (Short «v75»)])
                                      (Mat (Var (Short «v70»))
                                         [(Pcon NONE [Pvar «v69»; Pvar «v68»],
                                           Let (SOME «v67»)
                                             (App Opapp
                                                [App Opapp
                                                   [Var (Long «List» (Short «map»));
                                                    App Opapp [Var (Short «lookup_1»); Var (Short «v68»)]];
                                                 Var (Short «v75»)])
                                             (Let (SOME «v66»)
                                                (App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp [Var (Short «freshen_exp»); Var (Short «v68»)];
                                                             Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v69»)];
                                                    Var (Short «v77»)])
                                                (Mat (Var (Short «v66»))
                                                   [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                                                     Tuple
                                                       [Var (Short «v65»);
                                                        Con (SOME (Short «Let»))
                                                          [App Opapp
                                                             [Var (Long «List» (Short «zip»));
                                                              Tuple [Var (Short «v67»); Var (Short «v71»)]];
                                                           Var (Short «v64»)]])])))]))]))]));
                     (Pcon (SOME (Short «Forallheap»)) [Pvar «v86»; Pvar «v85»],
                      Let (SOME «v84»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exps»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v86»)])
                        (Mat (Var (Short «v84»))
                           [(Pcon NONE [Pvar «v83»; Pvar «v82»],
                             Let (SOME «v81»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)];
                                            Var (Short «v99»)]; Var (Short «v100»)]; Var (Short «v83»)];
                                   Var (Short «v85»)])
                               (Mat (Var (Short «v81»))
                                  [(Pcon NONE [Pvar «v80»; Pvar «v79»],
                                    Tuple
                                      [Var (Short «v80»);
                                       Con (SOME (Short «Forallheap»)) [Var (Short «v82»); Var (Short «v79»)]])]))]));
                     (Pcon (SOME (Short «Prev»)) [Pvar «v90»],
                      Let (SOME «v89»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v100»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v90»)])
                        (Mat (Var (Short «v89»))
                           [(Pcon NONE [Pvar «v88»; Pvar «v87»],
                             Tuple [Var (Short «v88»); Con (SOME (Short «Prev»)) [Var (Short «v87»)]])]));
                     (Pcon (SOME (Short «Prevheap»)) [Pvar «v94»],
                      Let (SOME «v93»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v100»)]; Var (Short «v101»)]; Var (Short «v94»)])
                        (Mat (Var (Short «v93»))
                           [(Pcon NONE [Pvar «v92»; Pvar «v91»],
                             Tuple [Var (Short «v92»); Con (SOME (Short «Prevheap»)) [Var (Short «v91»)]])]));
                     (Pcon (SOME (Short «Setprev»)) [Pvar «v98»],
                      Let (SOME «v97»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v103»)]; Var (Short «v99»)];
                                  Var (Short «v103»)]; Var (Short «v101»)]; Var (Short «v98»)])
                        (Mat (Var (Short «v97»))
                           [(Pcon NONE [Pvar «v96»; Pvar «v95»],
                             Tuple [Var (Short «v96»); Con (SOME (Short «Setprev»)) [Var (Short «v95»)]])]))])))));
     («freshen_exps»,«v13»,
      Fun «v9»
        (Fun «v10»
           (Fun «v11»
              (Fun «v12»
                 (Mat (Var (Short «v12»))
                    [(Pcon (SOME (Short «[]»)) [],Tuple [Var (Short «v11»); Con (SOME (Short «[]»)) []]);
                     (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                      Let (SOME «v6»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [App Opapp [Var (Short «freshen_exp»); Var (Short «v13»)]; Var (Short «v9»)];
                                  Var (Short «v10»)]; Var (Short «v11»)]; Var (Short «v8»)])
                        (Mat (Var (Short «v6»))
                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                             Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exps»); Var (Short «v13»)]; Var (Short «v9»)];
                                         Var (Short «v10»)]; Var (Short «v5»)]; Var (Short «v7»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Tuple
                                      [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]])]))]))])))))]
    «freshen_exps» -/
def freshen_exps_v : v :=
  Recclosure (merge_env dafny_freshenProg_env_1 init_env)
    [(implode (lit "freshen_exp"), implode (lit "v103"),
        Fun (implode (lit "v99"))
          (Fun (implode (lit "v100"))
            (Fun (implode (lit "v101"))
              (Fun (implode (lit "v102"))
                (Mat (Ident («namespace».Short (implode (lit "v102"))))
                  [(Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v1"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v101"))),
                          Con (some («namespace».Short (implode (lit "Lit"))))
                            [Ident («namespace».Short (implode (lit "v1")))]]),
                    (Pcon (some («namespace».Short (implode (lit "Var")))) [Pvar (implode (lit "v2"))],
                      Con none
                        [Ident («namespace».Short (implode (lit "v101"))),
                          Con (some («namespace».Short (implode (lit "Var"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "lookup_1"))),
                                      Ident («namespace».Short (implode (lit "v103")))],
                                  Ident («namespace».Short (implode (lit "v2")))]]]),
                    (Pcon (some («namespace».Short (implode (lit "Exp_if"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v14")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Let (some (implode (lit "v8")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v13")))])
                                (Mat (Ident («namespace».Short (implode (lit "v8"))))
                                  [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                      Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                            Ident («namespace».Short (implode (lit "v103")))],
                                                        Ident («namespace».Short (implode (lit "v99")))],
                                                    Ident («namespace».Short (implode (lit "v100")))],
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            Ident («namespace».Short (implode (lit "v12")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                  Con (some («namespace».Short (implode (lit "Exp_if"))))
                                                    [Ident («namespace».Short (implode (lit "v9"))),
                                                      Ident («namespace».Short (implode (lit "v6"))),
                                                      Ident («namespace».Short (implode (lit "v3")))]])]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Unop"))))
                        [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                      Let (some (implode (lit "v17")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v18")))])
                        (Mat (Ident («namespace».Short (implode (lit "v17"))))
                          [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v16"))),
                                  Con (some («namespace».Short (implode (lit "Unop"))))
                                    [Ident («namespace».Short (implode (lit "v19"))),
                                      Ident («namespace».Short (implode (lit "v15")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Binop"))))
                        [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                      Let (some (implode (lit "v25")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v27")))])
                        (Mat (Ident («namespace».Short (implode (lit "v25"))))
                          [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                              Let (some (implode (lit "v22")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v24")))],
                                    Ident («namespace».Short (implode (lit "v26")))])
                                (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                  [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v21"))),
                                          Con (some («namespace».Short (implode (lit "Binop"))))
                                            [Ident («namespace».Short (implode (lit "v28"))),
                                              Ident («namespace».Short (implode (lit "v23"))),
                                              Ident («namespace».Short (implode (lit "v20")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Arrlen")))) [Pvar (implode (lit "v32"))],
                      Let (some (implode (lit "v31")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v32")))])
                        (Mat (Ident («namespace».Short (implode (lit "v31"))))
                          [(Pcon none [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v30"))),
                                  Con (some («namespace».Short (implode (lit "Arrlen"))))
                                    [Ident («namespace».Short (implode (lit "v29")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Arrsel"))))
                        [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                      Let (some (implode (lit "v38")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v40")))])
                        (Mat (Ident («namespace».Short (implode (lit "v38"))))
                          [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                              Let (some (implode (lit "v35")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v37")))],
                                    Ident («namespace».Short (implode (lit "v39")))])
                                (Mat (Ident («namespace».Short (implode (lit "v35"))))
                                  [(Pcon none [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v34"))),
                                          Con (some («namespace».Short (implode (lit "Arrsel"))))
                                            [Ident («namespace».Short (implode (lit "v36"))),
                                              Ident («namespace».Short (implode (lit "v33")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Funcall"))))
                        [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                      Let (some (implode (lit "v43")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v44")))])
                        (Mat (Ident («namespace».Short (implode (lit "v43"))))
                          [(Pcon none [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v42"))),
                                  Con (some («namespace».Short (implode (lit "Funcall"))))
                                    [Ident («namespace».Short (implode (lit "v45"))),
                                      Ident («namespace».Short (implode (lit "v41")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Forall"))))
                        [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                      Mat (Ident («namespace».Short (implode (lit "v55"))))
                        [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                            Let (some (implode (lit "v51")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "add_fresh"))),
                                          Ident («namespace».Short (implode (lit "v103")))],
                                      Ident («namespace».Short (implode (lit "v101")))],
                                  Ident («namespace».Short (implode (lit "v53")))])
                              (Mat (Ident («namespace».Short (implode (lit "v51"))))
                                [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                    Let (some (implode (lit "v48")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                          Ident («namespace».Short (implode (lit "v49")))],
                                                      Ident («namespace».Short (implode (lit "v99")))],
                                                  Ident («namespace».Short (implode (lit "v100")))],
                                              Ident («namespace».Short (implode (lit "v50")))],
                                          Ident («namespace».Short (implode (lit "v54")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                        [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v47"))),
                                                Con (some («namespace».Short (implode (lit "Forall"))))
                                                  [Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "lookup_1"))),
                                                                Ident («namespace».Short (implode (lit "v49")))],
                                                            Ident («namespace».Short (implode (lit "v53")))],
                                                        Ident («namespace».Short (implode (lit "v52")))],
                                                    Ident («namespace».Short (implode (lit "v46")))]])]))]))]),
                    (Pcon (some («namespace».Short (implode (lit "Old")))) [Pvar (implode (lit "v59"))],
                      Let (some (implode (lit "v58")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v99")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v59")))])
                        (Mat (Ident («namespace».Short (implode (lit "v58"))))
                          [(Pcon none [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v57"))),
                                  Con (some («namespace».Short (implode (lit "Old"))))
                                    [Ident («namespace».Short (implode (lit "v56")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Oldheap")))) [Pvar (implode (lit "v63"))],
                      Let (some (implode (lit "v62")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v63")))])
                        (Mat (Ident («namespace».Short (implode (lit "v62"))))
                          [(Pcon none [Pvar (implode (lit "v61")), Pvar (implode (lit "v60"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v61"))),
                                  Con (some («namespace».Short (implode (lit "Oldheap"))))
                                    [Ident («namespace».Short (implode (lit "v60")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Let"))))
                        [Pvar (implode (lit "v78")), Pvar (implode (lit "v77"))],
                      Let (some (implode (lit "v76")))
                        (App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "unzip")))),
                            Ident («namespace».Short (implode (lit "v78")))])
                        (Mat (Ident («namespace».Short (implode (lit "v76"))))
                          [(Pcon none [Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                              Let (some (implode (lit "v73")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v101")))],
                                    Ident («namespace».Short (implode (lit "v74")))])
                                (Mat (Ident («namespace».Short (implode (lit "v73"))))
                                  [(Pcon none [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                                      Let (some (implode (lit "v70")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "map_add_fresh"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v72")))],
                                            Ident («namespace».Short (implode (lit "v75")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v70"))))
                                          [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                              Let (some (implode (lit "v67")))
                                                (App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "List"))
                                                            («namespace».Short (implode (lit "map")))),
                                                        App Opapp
                                                          [Ident («namespace».Short (implode (lit "lookup_1"))),
                                                            Ident («namespace».Short (implode (lit "v68")))]],
                                                    Ident («namespace».Short (implode (lit "v75")))])
                                                (Let (some (implode (lit "v66")))
                                                  (App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "freshen_exp"))),
                                                                      Ident («namespace».Short (implode (lit "v68")))],
                                                                  Ident («namespace».Short (implode (lit "v99")))],
                                                              Ident («namespace».Short (implode (lit "v100")))],
                                                          Ident («namespace».Short (implode (lit "v69")))],
                                                      Ident («namespace».Short (implode (lit "v77")))])
                                                  (Mat (Ident («namespace».Short (implode (lit "v66"))))
                                                    [(Pcon none
                                                          [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                                                        Con none
                                                          [Ident («namespace».Short (implode (lit "v65"))),
                                                            Con (some («namespace».Short (implode (lit "Let"))))
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "zip")))),
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v67"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v71")))]],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v64")))]])])))]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Forallheap"))))
                        [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                      Let (some (implode (lit "v84")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v86")))])
                        (Mat (Ident («namespace».Short (implode (lit "v84"))))
                          [(Pcon none [Pvar (implode (lit "v83")), Pvar (implode (lit "v82"))],
                              Let (some (implode (lit "v81")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                    Ident («namespace».Short (implode (lit "v103")))],
                                                Ident («namespace».Short (implode (lit "v99")))],
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v83")))],
                                    Ident («namespace».Short (implode (lit "v85")))])
                                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                                  [(Pcon none [Pvar (implode (lit "v80")), Pvar (implode (lit "v79"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v80"))),
                                          Con (some («namespace».Short (implode (lit "Forallheap"))))
                                            [Ident («namespace».Short (implode (lit "v82"))),
                                              Ident («namespace».Short (implode (lit "v79")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Prev")))) [Pvar (implode (lit "v90"))],
                      Let (some (implode (lit "v89")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v100")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v90")))])
                        (Mat (Ident («namespace».Short (implode (lit "v89"))))
                          [(Pcon none [Pvar (implode (lit "v88")), Pvar (implode (lit "v87"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v88"))),
                                  Con (some («namespace».Short (implode (lit "Prev"))))
                                    [Ident («namespace».Short (implode (lit "v87")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Prevheap")))) [Pvar (implode (lit "v94"))],
                      Let (some (implode (lit "v93")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v100")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v94")))])
                        (Mat (Ident («namespace».Short (implode (lit "v93"))))
                          [(Pcon none [Pvar (implode (lit "v92")), Pvar (implode (lit "v91"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v92"))),
                                  Con (some («namespace».Short (implode (lit "Prevheap"))))
                                    [Ident («namespace».Short (implode (lit "v91")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Setprev")))) [Pvar (implode (lit "v98"))],
                      Let (some (implode (lit "v97")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v103")))],
                                        Ident («namespace».Short (implode (lit "v99")))],
                                    Ident («namespace».Short (implode (lit "v103")))],
                                Ident («namespace».Short (implode (lit "v101")))],
                            Ident («namespace».Short (implode (lit "v98")))])
                        (Mat (Ident («namespace».Short (implode (lit "v97"))))
                          [(Pcon none [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v96"))),
                                  Con (some («namespace».Short (implode (lit "Setprev"))))
                                    [Ident («namespace».Short (implode (lit "v95")))]])]))]))))),
      (implode (lit "freshen_exps"), implode (lit "v13"),
        Fun (implode (lit "v9"))
          (Fun (implode (lit "v10"))
            (Fun (implode (lit "v11"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v11"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v10")))],
                                Ident («namespace».Short (implode (lit "v11")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                    Ident («namespace».Short (implode (lit "v13")))],
                                                Ident («namespace».Short (implode (lit "v9")))],
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Ident («namespace».Short (implode (lit "v1")))]])]))]))])))))]
    (implode (lit "freshen_exps"))

/- HOL4: dafny_freshenProg_env_2 =
  write «freshen_exp» freshen_exp_v (write «freshen_exps» freshen_exps_v dafny_freshenProg_env_1) -/
def dafny_freshenProg_env_2 : sem_env v :=
  write (implode (lit "freshen_exp")) freshen_exp_v
    (write (implode (lit "freshen_exps")) freshen_exps_v dafny_freshenProg_env_1)

/- HOL4: freshen_lhs_exp_v =
  Closure (merge_env dafny_freshenProg_env_2 init_env) «v11»
    (Fun «v12»
       (Fun «v13»
          (Fun «v10»
             (Fun «v14»
                (Mat (Var (Short «v14»))
                   [(Pcon (SOME (Short «Varlhs»)) [Pvar «v1»],
                     Tuple
                       [Var (Short «v10»);
                        Con (SOME (Short «Varlhs»))
                          [App Opapp [App Opapp [Var (Short «lookup_1»); Var (Short «v11»)]; Var (Short «v1»)]]]);
                    (Pcon (SOME (Short «Arrsellhs»)) [Pvar «v9»; Pvar «v8»],
                     Let (SOME «v7»)
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [App Opapp [Var (Short «freshen_exp»); Var (Short «v11»)]; Var (Short «v12»)];
                                 Var (Short «v13»)]; Var (Short «v10»)]; Var (Short «v9»)])
                       (Mat (Var (Short «v7»))
                          [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                            Let (SOME «v4»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «freshen_exp»); Var (Short «v11»)]; Var (Short «v12»)];
                                        Var (Short «v13»)]; Var (Short «v6»)]; Var (Short «v8»)])
                              (Mat (Var (Short «v4»))
                                 [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                                   Tuple
                                     [Var (Short «v3»);
                                      Con (SOME (Short «Arrsellhs»)) [Var (Short «v5»); Var (Short «v2»)]])]))]))]))))) -/
def freshen_lhs_exp_v : v :=
  Closure (merge_env dafny_freshenProg_env_2 init_env) (implode (lit "v11"))
    (Fun (implode (lit "v12"))
      (Fun (implode (lit "v13"))
        (Fun (implode (lit "v10"))
          (Fun (implode (lit "v14"))
            (Mat (Ident («namespace».Short (implode (lit "v14"))))
              [(Pcon (some («namespace».Short (implode (lit "Varlhs")))) [Pvar (implode (lit "v1"))],
                  Con none
                    [Ident («namespace».Short (implode (lit "v10"))),
                      Con (some («namespace».Short (implode (lit "Varlhs"))))
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "lookup_1"))),
                                  Ident («namespace».Short (implode (lit "v11")))],
                              Ident («namespace».Short (implode (lit "v1")))]]]),
                (Pcon (some («namespace».Short (implode (lit "Arrsellhs"))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Let (some (implode (lit "v7")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                        Ident («namespace».Short (implode (lit "v11")))],
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v13")))],
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v9")))])
                    (Mat (Ident («namespace».Short (implode (lit "v7"))))
                      [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                          Let (some (implode (lit "v4")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Ident («namespace».Short (implode (lit "v12")))],
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v6")))],
                                Ident («namespace».Short (implode (lit "v8")))])
                            (Mat (Ident («namespace».Short (implode (lit "v4"))))
                              [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v3"))),
                                      Con (some («namespace».Short (implode (lit "Arrsellhs"))))
                                        [Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v2")))]])]))]))])))))

/- HOL4: dafny_freshenProg_env_3 = write «freshen_lhs_exp» freshen_lhs_exp_v dafny_freshenProg_env_2 -/
def dafny_freshenProg_env_3 : sem_env v :=
  write (implode (lit "freshen_lhs_exp")) freshen_lhs_exp_v dafny_freshenProg_env_2

/- HOL4: freshen_lhs_exps_v =
  Recclosure (merge_env dafny_freshenProg_env_3 init_env)
    [(«freshen_lhs_exps»,«v9»,
      Fun «v10»
        (Fun «v11»
           (Fun «v13»
              (Fun «v12»
                 (Mat (Var (Short «v12»))
                    [(Pcon (SOME (Short «[]»)) [],Tuple [Var (Short «v13»); Con (SOME (Short «[]»)) []]);
                     (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                      Let (SOME «v6»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_lhs_exp»); Var (Short «v9»)]; Var (Short «v10»)];
                                  Var (Short «v11»)]; Var (Short «v13»)]; Var (Short «v8»)])
                        (Mat (Var (Short «v6»))
                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                             Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_lhs_exps»); Var (Short «v9»)];
                                            Var (Short «v10»)]; Var (Short «v11»)]; Var (Short «v5»)]; Var (Short «v7»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Tuple
                                      [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]])]))]))])))))]
    «freshen_lhs_exps» -/
def freshen_lhs_exps_v : v :=
  Recclosure (merge_env dafny_freshenProg_env_3 init_env)
    [(implode (lit "freshen_lhs_exps"), implode (lit "v9"),
        Fun (implode (lit "v10"))
          (Fun (implode (lit "v11"))
            (Fun (implode (lit "v13"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v13"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_lhs_exp"))),
                                            Ident («namespace».Short (implode (lit "v9")))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v11")))],
                                Ident («namespace».Short (implode (lit "v13")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_lhs_exps"))),
                                                    Ident («namespace».Short (implode (lit "v9")))],
                                                Ident («namespace».Short (implode (lit "v10")))],
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Ident («namespace».Short (implode (lit "v1")))]])]))]))])))))]
    (implode (lit "freshen_lhs_exps"))

/- HOL4: dafny_freshenProg_env_4 = write «freshen_lhs_exps» freshen_lhs_exps_v dafny_freshenProg_env_3 -/
def dafny_freshenProg_env_4 : sem_env v :=
  write (implode (lit "freshen_lhs_exps")) freshen_lhs_exps_v dafny_freshenProg_env_3

/- HOL4: freshen_rhs_exp_v =
  Closure (merge_env dafny_freshenProg_env_4 init_env) «v15»
    (Fun «v16»
       (Fun «v17»
          (Fun «v14»
             (Fun «v18»
                (Mat (Var (Short «v18»))
                   [(Pcon (SOME (Short «Exprhs»)) [Pvar «v4»],
                     Let (SOME «v3»)
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [App Opapp [Var (Short «freshen_exp»); Var (Short «v15»)]; Var (Short «v16»)];
                                 Var (Short «v17»)]; Var (Short «v14»)]; Var (Short «v4»)])
                       (Mat (Var (Short «v3»))
                          [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                            Tuple [Var (Short «v2»); Con (SOME (Short «Exprhs»)) [Var (Short «v1»)]])]));
                    (Pcon (SOME (Short «Arralloc»)) [Pvar «v13»; Pvar «v12»; Pvar «v11»],
                     Let (SOME «v10»)
                       (App Opapp
                          [App Opapp
                             [App Opapp
                                [App Opapp [App Opapp [Var (Short «freshen_exp»); Var (Short «v15»)]; Var (Short «v16»)];
                                 Var (Short «v17»)]; Var (Short «v14»)]; Var (Short «v13»)])
                       (Mat (Var (Short «v10»))
                          [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                            Let (SOME «v7»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «freshen_exp»); Var (Short «v15»)]; Var (Short «v16»)];
                                        Var (Short «v17»)]; Var (Short «v9»)]; Var (Short «v12»)])
                              (Mat (Var (Short «v7»))
                                 [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                   Tuple
                                     [Var (Short «v6»);
                                      Con (SOME (Short «Arralloc»))
                                        [Var (Short «v8»); Var (Short «v5»); Var (Short «v11»)]])]))]))]))))) -/
def freshen_rhs_exp_v : v :=
  Closure (merge_env dafny_freshenProg_env_4 init_env) (implode (lit "v15"))
    (Fun (implode (lit "v16"))
      (Fun (implode (lit "v17"))
        (Fun (implode (lit "v14"))
          (Fun (implode (lit "v18"))
            (Mat (Ident («namespace».Short (implode (lit "v18"))))
              [(Pcon (some («namespace».Short (implode (lit "Exprhs")))) [Pvar (implode (lit "v4"))],
                  Let (some (implode (lit "v3")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    Ident («namespace».Short (implode (lit "v16")))],
                                Ident («namespace».Short (implode (lit "v17")))],
                            Ident («namespace».Short (implode (lit "v14")))],
                        Ident («namespace».Short (implode (lit "v4")))])
                    (Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con none
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Con (some («namespace».Short (implode (lit "Exprhs"))))
                                [Ident («namespace».Short (implode (lit "v1")))]])])),
                (Pcon (some («namespace».Short (implode (lit "Arralloc"))))
                    [Pvar (implode (lit "v13")), Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                  Let (some (implode (lit "v10")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                        Ident («namespace».Short (implode (lit "v15")))],
                                    Ident («namespace».Short (implode (lit "v16")))],
                                Ident («namespace».Short (implode (lit "v17")))],
                            Ident («namespace».Short (implode (lit "v14")))],
                        Ident («namespace».Short (implode (lit "v13")))])
                    (Mat (Ident («namespace».Short (implode (lit "v10"))))
                      [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                          Let (some (implode (lit "v7")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                                Ident («namespace».Short (implode (lit "v15")))],
                                            Ident («namespace».Short (implode (lit "v16")))],
                                        Ident («namespace».Short (implode (lit "v17")))],
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Ident («namespace».Short (implode (lit "v12")))])
                            (Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v6"))),
                                      Con (some («namespace».Short (implode (lit "Arralloc"))))
                                        [Ident («namespace».Short (implode (lit "v8"))),
                                          Ident («namespace».Short (implode (lit "v5"))),
                                          Ident («namespace».Short (implode (lit "v11")))]])]))]))])))))

/- HOL4: dafny_freshenProg_env_5 = write «freshen_rhs_exp» freshen_rhs_exp_v dafny_freshenProg_env_4 -/
def dafny_freshenProg_env_5 : sem_env v :=
  write (implode (lit "freshen_rhs_exp")) freshen_rhs_exp_v dafny_freshenProg_env_4

/- HOL4: freshen_rhs_exps_v =
  Recclosure (merge_env dafny_freshenProg_env_5 init_env)
    [(«freshen_rhs_exps»,«v9»,
      Fun «v10»
        (Fun «v11»
           (Fun «v13»
              (Fun «v12»
                 (Mat (Var (Short «v12»))
                    [(Pcon (SOME (Short «[]»)) [],Tuple [Var (Short «v13»); Con (SOME (Short «[]»)) []]);
                     (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                      Let (SOME «v6»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_rhs_exp»); Var (Short «v9»)]; Var (Short «v10»)];
                                  Var (Short «v11»)]; Var (Short «v13»)]; Var (Short «v8»)])
                        (Mat (Var (Short «v6»))
                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                             Let (SOME «v3»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_rhs_exps»); Var (Short «v9»)];
                                            Var (Short «v10»)]; Var (Short «v11»)]; Var (Short «v5»)]; Var (Short «v7»)])
                               (Mat (Var (Short «v3»))
                                  [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                    Tuple
                                      [Var (Short «v2»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v1»)]])]))]))])))))]
    «freshen_rhs_exps» -/
def freshen_rhs_exps_v : v :=
  Recclosure (merge_env dafny_freshenProg_env_5 init_env)
    [(implode (lit "freshen_rhs_exps"), implode (lit "v9"),
        Fun (implode (lit "v10"))
          (Fun (implode (lit "v11"))
            (Fun (implode (lit "v13"))
              (Fun (implode (lit "v12"))
                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v13"))),
                          Con (some («namespace».Short (implode (lit "[]")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                      Let (some (implode (lit "v6")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_rhs_exp"))),
                                            Ident («namespace».Short (implode (lit "v9")))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v11")))],
                                Ident («namespace».Short (implode (lit "v13")))],
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Mat (Ident («namespace».Short (implode (lit "v6"))))
                          [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                              Let (some (implode (lit "v3")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_rhs_exps"))),
                                                    Ident («namespace».Short (implode (lit "v9")))],
                                                Ident («namespace».Short (implode (lit "v10")))],
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    Ident («namespace».Short (implode (lit "v7")))])
                                (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Ident («namespace».Short (implode (lit "v4"))),
                                              Ident («namespace».Short (implode (lit "v1")))]])]))]))])))))]
    (implode (lit "freshen_rhs_exps"))

/- HOL4: dafny_freshenProg_env_6 = write «freshen_rhs_exps» freshen_rhs_exps_v dafny_freshenProg_env_5 -/
def dafny_freshenProg_env_6 : sem_env v :=
  write (implode (lit "freshen_rhs_exps")) freshen_rhs_exps_v dafny_freshenProg_env_5

/- HOL4: freshen_stmt_v =
  Recclosure (merge_env dafny_freshenProg_env_6 init_env)
    [(«freshen_stmt»,«v78»,
      Fun «v79»
        (Fun «v80»
           (Fun «v77»
              (Fun «v81»
                 (Mat (Var (Short «v81»))
                    [(Pcon (SOME (Short «Skip»)) [],Tuple [Var (Short «v77»); Con (SOME (Short «Skip»)) []]);
                     (Pcon (SOME (Short «Assert»)) [Pvar «v4»],
                      Let (SOME «v3»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v78»)]; Var (Short «v79»)];
                                  Var (Short «v80»)]; Var (Short «v77»)]; Var (Short «v4»)])
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Tuple [Var (Short «v2»); Con (SOME (Short «Assert»)) [Var (Short «v1»)]])]));
                     (Pcon (SOME (Short «Then»)) [Pvar «v12»; Pvar «v11»],
                      Let (SOME «v10»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_stmt»); Var (Short «v78»)]; Var (Short «v79»)];
                                  Var (Short «v80»)]; Var (Short «v77»)]; Var (Short «v12»)])
                        (Mat (Var (Short «v10»))
                           [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                             Let (SOME «v7»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_stmt»); Var (Short «v78»)];
                                            Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v9»)];
                                   Var (Short «v11»)])
                               (Mat (Var (Short «v7»))
                                  [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                    Tuple
                                      [Var (Short «v6»); Con (SOME (Short «Then»)) [Var (Short «v8»); Var (Short «v5»)]])]))]));
                     (Pcon (SOME (Short «If»)) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
                      Let (SOME «v21»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v78»)]; Var (Short «v79»)];
                                  Var (Short «v80»)]; Var (Short «v77»)]; Var (Short «v24»)])
                        (Mat (Var (Short «v21»))
                           [(Pcon NONE [Pvar «v20»; Pvar «v19»],
                             Let (SOME «v18»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_stmt»); Var (Short «v78»)];
                                            Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v20»)];
                                   Var (Short «v23»)])
                               (Mat (Var (Short «v18»))
                                  [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                    Let (SOME «v15»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «freshen_stmt»); Var (Short «v78»)];
                                                   Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v17»)];
                                          Var (Short «v22»)])
                                      (Mat (Var (Short «v15»))
                                         [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                           Tuple
                                             [Var (Short «v14»);
                                              Con (SOME (Short «If»))
                                                [Var (Short «v19»); Var (Short «v16»); Var (Short «v13»)]])]))]))]));
                     (Pcon (SOME (Short «Dec»)) [Pvar «v35»; Pvar «v34»],
                      Let (SOME «v33») (Var (Short «v35»))
                        (Mat (Var (Short «v33»))
                           [(Pcon NONE [Pvar «v32»; Pvar «v31»],
                             Let (SOME «v30»)
                               (App Opapp
                                  [App Opapp [App Opapp [Var (Short «add_fresh»); Var (Short «v78»)]; Var (Short «v77»)];
                                   Var (Short «v32»)])
                               (Mat (Var (Short «v30»))
                                  [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                                    Let (SOME «v27»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «freshen_stmt»); Var (Short «v28»)];
                                                   Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v29»)];
                                          Var (Short «v34»)])
                                      (Mat (Var (Short «v27»))
                                         [(Pcon NONE [Pvar «v26»; Pvar «v25»],
                                           Tuple
                                             [Var (Short «v26»);
                                              Con (SOME (Short «Dec»))
                                                [Tuple
                                                   [App Opapp
                                                      [App Opapp [Var (Short «lookup_1»); Var (Short «v28»)];
                                                       Var (Short «v32»)]; Var (Short «v31»)]; Var (Short «v25»)]])]))]))]));
                     (Pcon (SOME (Short «Assign»)) [Pvar «v42»],
                      Let (SOME «v41»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_rhs_exps»); Var (Short «v78»)]; Var (Short «v79»)];
                                  Var (Short «v80»)]; Var (Short «v77»)];
                            App Opapp
                              [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)]; Var (Short «v42»)]])
                        (Mat (Var (Short «v41»))
                           [(Pcon NONE [Pvar «v40»; Pvar «v39»],
                             Let (SOME «v38»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_lhs_exps»); Var (Short «v78»)];
                                            Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v40»)];
                                   App Opapp
                                     [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)]; Var (Short «v42»)]])
                               (Mat (Var (Short «v38»))
                                  [(Pcon NONE [Pvar «v37»; Pvar «v36»],
                                    Tuple
                                      [Var (Short «v37»);
                                       Con (SOME (Short «Assign»))
                                         [App Opapp
                                            [Var (Long «List» (Short «zip»));
                                             Tuple [Var (Short «v36»); Var (Short «v39»)]]]])]))]));
                     (Pcon (SOME (Short «While»)) [Pvar «v62»; Pvar «v61»; Pvar «v60»; Pvar «v59»; Pvar «v58»],
                      Let (SOME «v57»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v78»)]; Var (Short «v79»)];
                                  Var (Short «v80»)]; Var (Short «v77»)]; Var (Short «v62»)])
                        (Mat (Var (Short «v57»))
                           [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                             Let (SOME «v54»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_exps»); Var (Short «v78»)];
                                            Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v56»)];
                                   Var (Short «v61»)])
                               (Mat (Var (Short «v54»))
                                  [(Pcon NONE [Pvar «v53»; Pvar «v52»],
                                    Let (SOME «v51»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «freshen_exps»); Var (Short «v78»)];
                                                   Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v53»)];
                                          Var (Short «v60»)])
                                      (Mat (Var (Short «v51»))
                                         [(Pcon NONE [Pvar «v50»; Pvar «v49»],
                                           Let (SOME «v48»)
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [App Opapp [Var (Short «freshen_exps»); Var (Short «v78»)];
                                                          Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v50»)];
                                                 Var (Short «v59»)])
                                             (Mat (Var (Short «v48»))
                                                [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                                                  Let (SOME «v45»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «freshen_stmt»); Var (Short «v78»)];
                                                                 Var (Short «v79»)]; Var (Short «v80»)];
                                                           Var (Short «v47»)]; Var (Short «v58»)])
                                                    (Mat (Var (Short «v45»))
                                                       [(Pcon NONE [Pvar «v44»; Pvar «v43»],
                                                         Tuple
                                                           [Var (Short «v44»);
                                                            Con (SOME (Short «While»))
                                                              [Var (Short «v55»); Var (Short «v52»); Var (Short «v49»);
                                                               Var (Short «v46»); Var (Short «v43»)]])]))]))]))]))]));
                     (Pcon (SOME (Short «Print»)) [Pvar «v67»; Pvar «v66»],
                      Let (SOME «v65»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exp»); Var (Short «v78»)]; Var (Short «v79»)];
                                  Var (Short «v80»)]; Var (Short «v77»)]; Var (Short «v67»)])
                        (Mat (Var (Short «v65»))
                           [(Pcon NONE [Pvar «v64»; Pvar «v63»],
                             Tuple
                               [Var (Short «v64»); Con (SOME (Short «Print»)) [Var (Short «v63»); Var (Short «v66»)]])]));
                     (Pcon (SOME (Short «Metcall»)) [Pvar «v76»; Pvar «v75»; Pvar «v74»],
                      Let (SOME «v73»)
                        (App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «freshen_exps»); Var (Short «v78»)]; Var (Short «v79»)];
                                  Var (Short «v80»)]; Var (Short «v77»)]; Var (Short «v74»)])
                        (Mat (Var (Short «v73»))
                           [(Pcon NONE [Pvar «v72»; Pvar «v71»],
                             Let (SOME «v70»)
                               (App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «freshen_lhs_exps»); Var (Short «v78»)];
                                            Var (Short «v79»)]; Var (Short «v80»)]; Var (Short «v72»)];
                                   Var (Short «v76»)])
                               (Mat (Var (Short «v70»))
                                  [(Pcon NONE [Pvar «v69»; Pvar «v68»],
                                    Tuple
                                      [Var (Short «v69»);
                                       Con (SOME (Short «Metcall»))
                                         [Var (Short «v68»); Var (Short «v75»); Var (Short «v71»)]])]))]));
                     (Pcon (SOME (Short «Return»)) [],Tuple [Var (Short «v77»); Con (SOME (Short «Return»)) []])])))))]
    «freshen_stmt» -/
def freshen_stmt_v : v :=
  Recclosure (merge_env dafny_freshenProg_env_6 init_env)
    [(implode (lit "freshen_stmt"), implode (lit "v78"),
        Fun (implode (lit "v79"))
          (Fun (implode (lit "v80"))
            (Fun (implode (lit "v77"))
              (Fun (implode (lit "v81"))
                (Mat (Ident («namespace».Short (implode (lit "v81"))))
                  [(Pcon (some («namespace».Short (implode (lit "Skip")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v77"))),
                          Con (some («namespace».Short (implode (lit "Skip")))) []]),
                    (Pcon (some («namespace».Short (implode (lit "Assert")))) [Pvar (implode (lit "v4"))],
                      Let (some (implode (lit "v3")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v77")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        (Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Con (some («namespace».Short (implode (lit "Assert"))))
                                    [Ident («namespace».Short (implode (lit "v1")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Then"))))
                        [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                      Let (some (implode (lit "v10")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_stmt"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v77")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v10"))))
                          [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                              Let (some (implode (lit "v7")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_stmt"))),
                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Ident («namespace».Short (implode (lit "v9")))],
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Mat (Ident («namespace».Short (implode (lit "v7"))))
                                  [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v6"))),
                                          Con (some («namespace».Short (implode (lit "Then"))))
                                            [Ident («namespace».Short (implode (lit "v8"))),
                                              Ident («namespace».Short (implode (lit "v5")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "If"))))
                        [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      Let (some (implode (lit "v21")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v77")))],
                            Ident («namespace».Short (implode (lit "v24")))])
                        (Mat (Ident («namespace».Short (implode (lit "v21"))))
                          [(Pcon none [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                              Let (some (implode (lit "v18")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_stmt"))),
                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Ident («namespace».Short (implode (lit "v20")))],
                                    Ident («namespace».Short (implode (lit "v23")))])
                                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                  [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                      Let (some (implode (lit "v15")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "freshen_stmt"))),
                                                            Ident («namespace».Short (implode (lit "v78")))],
                                                        Ident («namespace».Short (implode (lit "v79")))],
                                                    Ident («namespace».Short (implode (lit "v80")))],
                                                Ident («namespace».Short (implode (lit "v17")))],
                                            Ident («namespace».Short (implode (lit "v22")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                          [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v14"))),
                                                  Con (some («namespace».Short (implode (lit "If"))))
                                                    [Ident («namespace».Short (implode (lit "v19"))),
                                                      Ident («namespace».Short (implode (lit "v16"))),
                                                      Ident («namespace».Short (implode (lit "v13")))]])]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Dec"))))
                        [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                      Let (some (implode (lit "v33"))) (Ident («namespace».Short (implode (lit "v35"))))
                        (Mat (Ident («namespace».Short (implode (lit "v33"))))
                          [(Pcon none [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                              Let (some (implode (lit "v30")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "add_fresh"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v77")))],
                                    Ident («namespace».Short (implode (lit "v32")))])
                                (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                  [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                                      Let (some (implode (lit "v27")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "freshen_stmt"))),
                                                            Ident («namespace».Short (implode (lit "v28")))],
                                                        Ident («namespace».Short (implode (lit "v79")))],
                                                    Ident («namespace».Short (implode (lit "v80")))],
                                                Ident («namespace».Short (implode (lit "v29")))],
                                            Ident («namespace».Short (implode (lit "v34")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v27"))))
                                          [(Pcon none [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                              Con none
                                                [Ident («namespace».Short (implode (lit "v26"))),
                                                  Con (some («namespace».Short (implode (lit "Dec"))))
                                                    [Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident («namespace».Short (implode (lit "lookup_1"))),
                                                                  Ident («namespace».Short (implode (lit "v28")))],
                                                              Ident («namespace».Short (implode (lit "v32")))],
                                                          Ident («namespace».Short (implode (lit "v31")))],
                                                      Ident («namespace».Short (implode (lit "v25")))]])]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Assign")))) [Pvar (implode (lit "v42"))],
                      Let (some (implode (lit "v41")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_rhs_exps"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v77")))],
                            App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    Ident («namespace».Short (implode (lit "snd")))],
                                Ident («namespace».Short (implode (lit "v42")))]])
                        (Mat (Ident («namespace».Short (implode (lit "v41"))))
                          [(Pcon none [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
                              Let (some (implode (lit "v38")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_lhs_exps"))),
                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Ident («namespace».Short (implode (lit "v40")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "v42")))]])
                                (Mat (Ident («namespace».Short (implode (lit "v38"))))
                                  [(Pcon none [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v37"))),
                                          Con (some («namespace».Short (implode (lit "Assign"))))
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "zip")))),
                                                  Con none
                                                    [Ident («namespace».Short (implode (lit "v36"))),
                                                      Ident («namespace».Short (implode (lit "v39")))]]]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "While"))))
                        [Pvar (implode (lit "v62")), Pvar (implode (lit "v61")), Pvar (implode (lit "v60")),
                          Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                      Let (some (implode (lit "v57")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v77")))],
                            Ident («namespace».Short (implode (lit "v62")))])
                        (Mat (Ident («namespace».Short (implode (lit "v57"))))
                          [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                              Let (some (implode (lit "v54")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Ident («namespace».Short (implode (lit "v56")))],
                                    Ident («namespace».Short (implode (lit "v61")))])
                                (Mat (Ident («namespace».Short (implode (lit "v54"))))
                                  [(Pcon none [Pvar (implode (lit "v53")), Pvar (implode (lit "v52"))],
                                      Let (some (implode (lit "v51")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                            Ident («namespace».Short (implode (lit "v78")))],
                                                        Ident («namespace».Short (implode (lit "v79")))],
                                                    Ident («namespace».Short (implode (lit "v80")))],
                                                Ident («namespace».Short (implode (lit "v53")))],
                                            Ident («namespace».Short (implode (lit "v60")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v51"))))
                                          [(Pcon none [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                                              Let (some (implode (lit "v48")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "freshen_exps"))),
                                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                                Ident («namespace».Short (implode (lit "v79")))],
                                                            Ident («namespace».Short (implode (lit "v80")))],
                                                        Ident («namespace».Short (implode (lit "v50")))],
                                                    Ident («namespace».Short (implode (lit "v59")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v48"))))
                                                  [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                                                      Let (some (implode (lit "v45")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "freshen_stmt"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v78")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v79")))],
                                                                    Ident («namespace».Short (implode (lit "v80")))],
                                                                Ident («namespace».Short (implode (lit "v47")))],
                                                            Ident («namespace».Short (implode (lit "v58")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v45"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v44")),
                                                                  Pvar (implode (lit "v43"))],
                                                              Con none
                                                                [Ident («namespace».Short (implode (lit "v44"))),
                                                                  Con (some («namespace».Short (implode (lit "While"))))
                                                                    [Ident («namespace».Short (implode (lit "v55"))),
                                                                      Ident («namespace».Short (implode (lit "v52"))),
                                                                      Ident («namespace».Short (implode (lit "v49"))),
                                                                      Ident («namespace».Short (implode (lit "v46"))),
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v43")))]])]))]))]))]))])),
                    (Pcon (some («namespace».Short (implode (lit "Print"))))
                        [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                      Let (some (implode (lit "v65")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exp"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v77")))],
                            Ident («namespace».Short (implode (lit "v67")))])
                        (Mat (Ident («namespace».Short (implode (lit "v65"))))
                          [(Pcon none [Pvar (implode (lit "v64")), Pvar (implode (lit "v63"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v64"))),
                                  Con (some («namespace».Short (implode (lit "Print"))))
                                    [Ident («namespace».Short (implode (lit "v63"))),
                                      Ident («namespace».Short (implode (lit "v66")))]])])),
                    (Pcon (some («namespace».Short (implode (lit "Metcall"))))
                        [Pvar (implode (lit "v76")), Pvar (implode (lit "v75")), Pvar (implode (lit "v74"))],
                      Let (some (implode (lit "v73")))
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                            Ident («namespace».Short (implode (lit "v78")))],
                                        Ident («namespace».Short (implode (lit "v79")))],
                                    Ident («namespace».Short (implode (lit "v80")))],
                                Ident («namespace».Short (implode (lit "v77")))],
                            Ident («namespace».Short (implode (lit "v74")))])
                        (Mat (Ident («namespace».Short (implode (lit "v73"))))
                          [(Pcon none [Pvar (implode (lit "v72")), Pvar (implode (lit "v71"))],
                              Let (some (implode (lit "v70")))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "freshen_lhs_exps"))),
                                                    Ident («namespace».Short (implode (lit "v78")))],
                                                Ident («namespace».Short (implode (lit "v79")))],
                                            Ident («namespace».Short (implode (lit "v80")))],
                                        Ident («namespace».Short (implode (lit "v72")))],
                                    Ident («namespace».Short (implode (lit "v76")))])
                                (Mat (Ident («namespace».Short (implode (lit "v70"))))
                                  [(Pcon none [Pvar (implode (lit "v69")), Pvar (implode (lit "v68"))],
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v69"))),
                                          Con (some («namespace».Short (implode (lit "Metcall"))))
                                            [Ident («namespace».Short (implode (lit "v68"))),
                                              Ident («namespace».Short (implode (lit "v75"))),
                                              Ident («namespace».Short (implode (lit "v71")))]])]))])),
                    (Pcon (some («namespace».Short (implode (lit "Return")))) [],
                      Con none
                        [Ident («namespace».Short (implode (lit "v77"))),
                          Con (some («namespace».Short (implode (lit "Return")))) []])])))))]
    (implode (lit "freshen_stmt"))

/- HOL4: dafny_freshenProg_env_7 = write «freshen_stmt» freshen_stmt_v dafny_freshenProg_env_6 -/
def dafny_freshenProg_env_7 : sem_env v :=
  write (implode (lit "freshen_stmt")) freshen_stmt_v dafny_freshenProg_env_6

/- HOL4: freshen_member_v =
  Closure (merge_env dafny_freshenProg_env_7 init_env) «v68»
    (Mat (Var (Short «v68»))
       [(Pcon (SOME (Short «Method»))
           [Pvar «v41»; Pvar «v40»; Pvar «v39»; Pvar «v38»; Pvar «v37»; Pvar «v36»; Pvar «v35»; Pvar «v34»; Pvar «v33»],
         Let (SOME «v32») (App Opapp [Var (Long «List» (Short «unzip»)); Var (Short «v40»)])
           (Mat (Var (Short «v32»))
              [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                Let (SOME «v29»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «map_add_fresh»); Con (SOME (Short «[]»)) []]; Lit (IntLit 0)];
                      Var (Short «v31»)])
                  (Mat (Var (Short «v29»))
                     [(Pcon NONE [Pvar «v28»; Pvar «v27»],
                       Let (SOME «v26»)
                         (App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «map»)); App Opapp [Var (Short «lookup_1»); Var (Short «v27»)]];
                             Var (Short «v31»)])
                         (Let (SOME «v25») (App Opapp [Var (Long «List» (Short «unzip»)); Var (Short «v35»)])
                            (Mat (Var (Short «v25»))
                               [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                 Let (SOME «v22»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp [Var (Short «map_add_fresh»); Var (Short «v27»)]; Var (Short «v28»)];
                                       Var (Short «v24»)])
                                   (Mat (Var (Short «v22»))
                                      [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                        Let (SOME «v19»)
                                          (App Opapp
                                             [App Opapp
                                                [Var (Long «List» (Short «map»));
                                                 App Opapp [Var (Short «lookup_1»); Var (Short «v20»)]];
                                              Var (Short «v24»)])
                                          (Let (SOME «v18»)
                                             (App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp
                                                         [App Opapp [Var (Short «freshen_exps»); Var (Short «v20»)];
                                                          Var (Short «v20»)]; Var (Short «v20»)]; Var (Short «v21»)];
                                                 Var (Short «v39»)])
                                             (Mat (Var (Short «v18»))
                                                [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                                  Let (SOME «v15»)
                                                    (App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [Var (Short «freshen_exps»); Var (Short «v20»)];
                                                                 Var (Short «v20»)]; Var (Short «v20»)];
                                                           Var (Short «v17»)]; Var (Short «v38»)])
                                                    (Mat (Var (Short «v15»))
                                                       [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                                         Let (SOME «v12»)
                                                           (App Opapp
                                                              [App Opapp
                                                                 [App Opapp
                                                                    [App Opapp
                                                                       [App Opapp
                                                                          [Var (Short «freshen_exps»);
                                                                           Var (Short «v20»)]; Var (Short «v20»)];
                                                                     Var (Short «v20»)]; Var (Short «v14»)];
                                                               Var (Short «v37»)])
                                                           (Mat (Var (Short «v12»))
                                                              [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                                                Let (SOME «v9»)
                                                                  (App Opapp
                                                                     [App Opapp
                                                                        [App Opapp
                                                                           [App Opapp
                                                                              [App Opapp
                                                                                 [Var (Short «freshen_exps»);
                                                                                  Var (Short «v20»)]; Var (Short «v20»)];
                                                                            Var (Short «v20»)]; Var (Short «v11»)];
                                                                      Var (Short «v36»)])
                                                                  (Mat (Var (Short «v9»))
                                                                     [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                                                                       Let (SOME «v6»)
                                                                         (App Opapp
                                                                            [App Opapp
                                                                               [App Opapp
                                                                                  [App Opapp
                                                                                     [App Opapp
                                                                                        [Var (Short «freshen_exps»);
                                                                                         Var (Short «v20»)];
                                                                                      Var (Short «v20»)];
                                                                                   Var (Short «v20»)]; Var (Short «v8»)];
                                                                             Var (Short «v34»)])
                                                                         (Mat (Var (Short «v6»))
                                                                            [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                                                              Let (SOME «v3»)
                                                                                (App Opapp
                                                                                   [App Opapp
                                                                                      [App Opapp
                                                                                         [App Opapp
                                                                                            [App Opapp
                                                                                               [Var
                                                                                                  (Short «freshen_stmt»);
                                                                                                Var (Short «v20»)];
                                                                                             Var (Short «v20»)];
                                                                                          Var (Short «v20»)];
                                                                                       Var (Short «v5»)];
                                                                                    Var (Short «v33»)])
                                                                                (Mat (Var (Short «v3»))
                                                                                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                                                                     Con (SOME (Short «Method»))
                                                                                       [Var (Short «v41»);
                                                                                        App Opapp
                                                                                          [Var
                                                                                             (Long «List» (Short «zip»));
                                                                                           Tuple
                                                                                             [Var (Short «v26»);
                                                                                              Var (Short «v30»)]];
                                                                                        Var (Short «v16»);
                                                                                        Var (Short «v13»);
                                                                                        Var (Short «v10»);
                                                                                        Var (Short «v7»);
                                                                                        App Opapp
                                                                                          [Var
                                                                                             (Long «List» (Short «zip»));
                                                                                           Tuple
                                                                                             [Var (Short «v19»);
                                                                                              Var (Short «v23»)]];
                                                                                        Var (Short «v4»);
                                                                                        Var (Short «v1»)])]))]))]))]))]))])))]))])))]))]));
        (Pcon (SOME (Short «Function»))
           [Pvar «v67»; Pvar «v66»; Pvar «v65»; Pvar «v64»; Pvar «v63»; Pvar «v62»; Pvar «v61»],
         Let (SOME «v60») (App Opapp [Var (Long «List» (Short «unzip»)); Var (Short «v66»)])
           (Mat (Var (Short «v60»))
              [(Pcon NONE [Pvar «v59»; Pvar «v58»],
                Let (SOME «v57»)
                  (App Opapp
                     [App Opapp [App Opapp [Var (Short «map_add_fresh»); Con (SOME (Short «[]»)) []]; Lit (IntLit 0)];
                      Var (Short «v59»)])
                  (Mat (Var (Short «v57»))
                     [(Pcon NONE [Pvar «v56»; Pvar «v55»],
                       Let (SOME «v54»)
                         (App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «map»)); App Opapp [Var (Short «lookup_1»); Var (Short «v55»)]];
                             Var (Short «v59»)])
                         (Let (SOME «v53»)
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp
                                        [App Opapp [Var (Short «freshen_exps»); Var (Short «v55»)]; Var (Short «v55»)];
                                      Var (Short «v55»)]; Var (Short «v56»)]; Var (Short «v64»)])
                            (Mat (Var (Short «v53»))
                               [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                                 Let (SOME «v50»)
                                   (App Opapp
                                      [App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [App Opapp [Var (Short «freshen_exps»); Var (Short «v55»)];
                                                Var (Short «v55»)]; Var (Short «v55»)]; Var (Short «v52»)];
                                       Var (Short «v63»)])
                                   (Mat (Var (Short «v50»))
                                      [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                                        Let (SOME «v47»)
                                          (App Opapp
                                             [App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [App Opapp [Var (Short «freshen_exps»); Var (Short «v55»)];
                                                       Var (Short «v55»)]; Var (Short «v55»)]; Var (Short «v49»)];
                                              Var (Short «v62»)])
                                          (Mat (Var (Short «v47»))
                                             [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                                               Let (SOME «v44»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp [Var (Short «freshen_exp»); Var (Short «v55»)];
                                                              Var (Short «v55»)]; Var (Short «v55»)]; Var (Short «v46»)];
                                                     Var (Short «v61»)])
                                                 (Mat (Var (Short «v44»))
                                                    [(Pcon NONE [Pvar «v43»; Pvar «v42»],
                                                      Con (SOME (Short «Function»))
                                                        [Var (Short «v67»);
                                                         App Opapp
                                                           [Var (Long «List» (Short «zip»));
                                                            Tuple [Var (Short «v54»); Var (Short «v58»)]];
                                                         Var (Short «v65»); Var (Short «v51»); Var (Short «v48»);
                                                         Var (Short «v45»); Var (Short «v42»)])]))]))]))])))]))]))]) -/
def freshen_member_v : v :=
  Closure (merge_env dafny_freshenProg_env_7 init_env) (implode (lit "v68"))
    (Mat (Ident («namespace».Short (implode (lit "v68"))))
      [(Pcon (some («namespace».Short (implode (lit "Method"))))
            [Pvar (implode (lit "v41")), Pvar (implode (lit "v40")), Pvar (implode (lit "v39")),
              Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36")),
              Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
          Let (some (implode (lit "v32")))
            (App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "unzip")))),
                Ident («namespace».Short (implode (lit "v40")))])
            (Mat (Ident («namespace».Short (implode (lit "v32"))))
              [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  Let (some (implode (lit "v29")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "map_add_fresh"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v31")))])
                    (Mat (Ident («namespace».Short (implode (lit "v29"))))
                      [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                          Let (some (implode (lit "v26")))
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "lookup_1"))),
                                        Ident («namespace».Short (implode (lit "v27")))]],
                                Ident («namespace».Short (implode (lit "v31")))])
                            (Let (some (implode (lit "v25")))
                              (App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List"))
                                      («namespace».Short (implode (lit "unzip")))),
                                  Ident («namespace».Short (implode (lit "v35")))])
                              (Mat (Ident («namespace».Short (implode (lit "v25"))))
                                [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                    Let (some (implode (lit "v22")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "map_add_fresh"))),
                                                  Ident («namespace».Short (implode (lit "v27")))],
                                              Ident («namespace».Short (implode (lit "v28")))],
                                          Ident («namespace».Short (implode (lit "v24")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                        [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                                            Let (some (implode (lit "v19")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "map")))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "lookup_1"))),
                                                          Ident («namespace».Short (implode (lit "v20")))]],
                                                  Ident («namespace».Short (implode (lit "v24")))])
                                              (Let (some (implode (lit "v18")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "freshen_exps"))),
                                                                    Ident («namespace».Short (implode (lit "v20")))],
                                                                Ident («namespace».Short (implode (lit "v20")))],
                                                            Ident («namespace».Short (implode (lit "v20")))],
                                                        Ident («namespace».Short (implode (lit "v21")))],
                                                    Ident («namespace».Short (implode (lit "v39")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v18"))))
                                                  [(Pcon none [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                                                      Let (some (implode (lit "v15")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "freshen_exps"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v20")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v20")))],
                                                                    Ident («namespace».Short (implode (lit "v20")))],
                                                                Ident («namespace».Short (implode (lit "v17")))],
                                                            Ident («namespace».Short (implode (lit "v38")))])
                                                        (Mat (Ident («namespace».Short (implode (lit "v15"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v14")),
                                                                  Pvar (implode (lit "v13"))],
                                                              Let (some (implode (lit "v12")))
                                                                (App Opapp
                                                                  [App Opapp
                                                                      [App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "freshen_exps"))),
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v20")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v20")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v20")))],
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v14")))],
                                                                    Ident («namespace».Short (implode (lit "v37")))])
                                                                (Mat (Ident («namespace».Short (implode (lit "v12"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v11")),
                                                                          Pvar (implode (lit "v10"))],
                                                                      Let (some (implode (lit "v9")))
                                                                        (App Opapp
                                                                          [App Opapp
                                                                              [App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "freshen_exps"))),
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v20")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v20")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v20")))],
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v11")))],
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v36")))])
                                                                        (Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v9"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v8")),
                                                                                  Pvar (implode (lit "v7"))],
                                                                              Let (some (implode (lit "v6")))
                                                                                (App Opapp
                                                                                  [App Opapp
                                                                                      [App Opapp
                                                                                          [App Opapp
                                                                                              [App Opapp
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "freshen_exps"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v20")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v20")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v20")))],
                                                                                        Ident
                                                                                          («namespace».Short
                                                                                            (implode (lit "v8")))],
                                                                                    Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v34")))])
                                                                                (Mat
                                                                                  (Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v6"))))
                                                                                  [(Pcon none
                                                                                        [Pvar (implode (lit "v5")),
                                                                                          Pvar (implode (lit "v4"))],
                                                                                      Let (some (implode (lit "v3")))
                                                                                        (App Opapp
                                                                                          [App Opapp
                                                                                              [App Opapp
                                                                                                  [App Opapp
                                                                                                      [App Opapp
                                                                                                          [Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "freshen_stmt"))),
                                                                                                            Ident
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "v20")))],
                                                                                                        Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v20")))],
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v20")))],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v5")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode (lit "v33")))])
                                                                                        (Mat
                                                                                          (Ident
                                                                                            («namespace».Short
                                                                                              (implode (lit "v3"))))
                                                                                          [(Pcon none
                                                                                                [Pvar
                                                                                                    (implode
                                                                                                      (lit "v2")),
                                                                                                  Pvar
                                                                                                    (implode
                                                                                                      (lit "v1"))],
                                                                                              Con
                                                                                                (some
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Method"))))
                                                                                                [Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v41"))),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "List"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "zip")))),
                                                                                                      Con none
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v26"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v30")))]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v16"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v13"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v10"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v7"))),
                                                                                                  App Opapp
                                                                                                    [Ident
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "List"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "zip")))),
                                                                                                      Con none
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v19"))),
                                                                                                          Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v23")))]],
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "v4"))),
                                                                                                  Ident
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "v1")))])]))]))]))]))]))])))]))])))]))])),
        (Pcon (some («namespace».Short (implode (lit "Function"))))
            [Pvar (implode (lit "v67")), Pvar (implode (lit "v66")), Pvar (implode (lit "v65")),
              Pvar (implode (lit "v64")), Pvar (implode (lit "v63")), Pvar (implode (lit "v62")),
              Pvar (implode (lit "v61"))],
          Let (some (implode (lit "v60")))
            (App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "unzip")))),
                Ident («namespace».Short (implode (lit "v66")))])
            (Mat (Ident («namespace».Short (implode (lit "v60"))))
              [(Pcon none [Pvar (implode (lit "v59")), Pvar (implode (lit "v58"))],
                  Let (some (implode (lit "v57")))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "map_add_fresh"))),
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Lit (IntLit (int_of_num 0))],
                        Ident («namespace».Short (implode (lit "v59")))])
                    (Mat (Ident («namespace».Short (implode (lit "v57"))))
                      [(Pcon none [Pvar (implode (lit "v56")), Pvar (implode (lit "v55"))],
                          Let (some (implode (lit "v54")))
                            (App Opapp
                              [App Opapp
                                  [Ident
                                      («namespace».Long (implode (lit "List"))
                                        («namespace».Short (implode (lit "map")))),
                                    App Opapp
                                      [Ident («namespace».Short (implode (lit "lookup_1"))),
                                        Ident («namespace».Short (implode (lit "v55")))]],
                                Ident («namespace».Short (implode (lit "v59")))])
                            (Let (some (implode (lit "v53")))
                              (App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                  Ident («namespace».Short (implode (lit "v55")))],
                                              Ident («namespace».Short (implode (lit "v55")))],
                                          Ident («namespace».Short (implode (lit "v55")))],
                                      Ident («namespace».Short (implode (lit "v56")))],
                                  Ident («namespace».Short (implode (lit "v64")))])
                              (Mat (Ident («namespace».Short (implode (lit "v53"))))
                                [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                                    Let (some (implode (lit "v50")))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "freshen_exps"))),
                                                          Ident («namespace».Short (implode (lit "v55")))],
                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                  Ident («namespace».Short (implode (lit "v55")))],
                                              Ident («namespace».Short (implode (lit "v52")))],
                                          Ident («namespace».Short (implode (lit "v63")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v50"))))
                                        [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                                            Let (some (implode (lit "v47")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Short (implode (lit "freshen_exps"))),
                                                                  Ident («namespace».Short (implode (lit "v55")))],
                                                              Ident («namespace».Short (implode (lit "v55")))],
                                                          Ident («namespace».Short (implode (lit "v55")))],
                                                      Ident («namespace».Short (implode (lit "v49")))],
                                                  Ident («namespace».Short (implode (lit "v62")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v47"))))
                                                [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                                    Let (some (implode (lit "v44")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "freshen_exp"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v55")))],
                                                                      Ident («namespace».Short (implode (lit "v55")))],
                                                                  Ident («namespace».Short (implode (lit "v55")))],
                                                              Ident («namespace».Short (implode (lit "v46")))],
                                                          Ident («namespace».Short (implode (lit "v61")))])
                                                      (Mat (Ident («namespace».Short (implode (lit "v44"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                                                            Con (some («namespace».Short (implode (lit "Function"))))
                                                              [Ident («namespace».Short (implode (lit "v67"))),
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "zip")))),
                                                                    Con none
                                                                      [Ident («namespace».Short (implode (lit "v54"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v58")))]],
                                                                Ident («namespace».Short (implode (lit "v65"))),
                                                                Ident («namespace».Short (implode (lit "v51"))),
                                                                Ident («namespace».Short (implode (lit "v48"))),
                                                                Ident («namespace».Short (implode (lit "v45"))),
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v42")))])]))]))]))])))]))]))])

/- HOL4: dafny_freshenProg_env_8 = write «freshen_member» freshen_member_v dafny_freshenProg_env_7 -/
def dafny_freshenProg_env_8 : sem_env v :=
  write (implode (lit "freshen_member")) freshen_member_v dafny_freshenProg_env_7

/- HOL4: freshen_program_v =
  Closure (merge_env dafny_freshenProg_env_8 init_env) «v2»
    (Mat (Var (Short «v2»))
       [(Pcon (SOME (Short «Program»)) [Pvar «v1»],
         Con (SOME (Short «Program»))
           [App Opapp [App Opapp [Var (Long «List» (Short «map»)); Var (Short «freshen_member»)]; Var (Short «v1»)]])]) -/
def freshen_program_v : v :=
  Closure (merge_env dafny_freshenProg_env_8 init_env) (implode (lit "v2"))
    (Mat (Ident («namespace».Short (implode (lit "v2"))))
      [(Pcon (some («namespace».Short (implode (lit "Program")))) [Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "Program"))))
            [App Opapp
                [App Opapp
                    [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                      Ident («namespace».Short (implode (lit "freshen_member")))],
                  Ident («namespace».Short (implode (lit "v1")))]])])

/- HOL4: dafny_freshenProg_env_9 = write «freshen_program» freshen_program_v dafny_freshenProg_env_8 -/
def dafny_freshenProg_env_9 : sem_env v :=
  write (implode (lit "freshen_program")) freshen_program_v dafny_freshenProg_env_8

end dafny_freshenProg
