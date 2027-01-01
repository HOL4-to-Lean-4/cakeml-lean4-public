import CakeML.Compiler.Bootstrap.Translation.Generated.HolBaseProg
import CakeML.Compiler.Bootstrap.Translation.Generated.ExplorerProg2
import CakeML.Basis.AstProg
import CakeML.Basis.ListProgSaved
import CakeML.Basis.MapProg
import CakeML.Basis.MapProgSaved
import CakeML.Basis.Pure.Mlstring
import CakeML.Candle.Standard.MlKernel.MlHolKernelFunsProg
import CakeML.Compiler.Backend.BackendCommon
import CakeML.Compiler.Backend.FlatLang
import CakeML.Compiler.Backend.PatternMatching.PatternCommon
import CakeML.Compiler.Backend.PatternMatching.PatternExh
import CakeML.Compiler.Backend.PatternMatching.PatternSemantics
import CakeML.Compiler.Backend.SourceDce
import CakeML.Compiler.Backend.SourceEvalInit
import CakeML.Compiler.Backend.SourceLiftConsts
import CakeML.Compiler.Backend.SourceToFlat
import CakeML.Compiler.Bootstrap.Translation.ExplorerProg
import CakeML.Compiler.Bootstrap.Translation.FromCakeProg
import CakeML.Compiler.Bootstrap.Translation.FromFlatProg
import CakeML.Compiler.Bootstrap.Translation.FromLabProg
import CakeML.Compiler.Bootstrap.Translation.HolBaseProg
import CakeML.Compiler.Repl.ReplModuleProg
import CakeML.CvTranslator.CvNested
import CakeML.Prelude.BackendMetadataSizes
import CakeML.Prelude.BackendRecordSizes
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
import CakeML.Semantics.Semantics
import CakeML.Translator.MlProg
import CakeML.Translator.MlTranslator
import CakeML.Translator.StdPrelude
import CakeML.Translator.StdPreludeSaved
import CakeML.Compiler.Bootstrap.Translation.Generated.FromLabProg2
import CakeML.Compiler.Bootstrap.Translation.Generated.FromFlatProg3
import CakeML.Prelude.M16Library
import CakeML.CvTranslator.Generated.CvLess
noncomputable section
set_option autoImplicit false
open Classical
set_option linter.unusedVariables false

namespace from_cakeProg
open HOL
open AstProg (DEC_TYPE EXP_TYPE LIT_TYPE)
open MapProg (FMAP_TYPE)
open ast (Andalso App Arith BoolT CharT Compare Con Equality Explode FromTo Fun Ident Implode IntLit IntT Leq Let ListAppend Log Lt Mat Opapp Orelse Pcon Pvar StrLit StrT Strcat Strlen Strsub Test arith dec lop op opb prim_type test)
open backend_common (bind_tag orphan_trace tra)
open explorerProg (BACKEND_COMMON_TRA_TYPE FLATLANG_EXP_TYPE)
open flatLang (bool_id)
open from_flatProg (from_flatProg_env_54)
open from_labProg (NAMESPACE_NAMESPACE_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE)
open hol_baseProg (SPTREE_SPT_TYPE)
open ml_hol_kernel_funsProg (init_axioms_v init_context_v init_term_constants_v init_type_constants_v)
open ml_prog (eval_rel init_env merge_env write write_cons write_mod)
open ml_translator (BOOL LIST_TYPE NUM PAIR_TYPE STRING_TYPE UNIT_TYPE build_state no_change_refs)
open mlstring (fast_compare implode mlstring)
open pattern_common (EmptyPos Pos position)
open pattern_exh (RefC TagC TupC ctor)
open pattern_semantics (Any Conj Cons Disj Fail Leaf LitEq PosTest Ref TagLenEq TypeFail dGuard dTest dTree)
open repl_moduleProg (Repl_init_readNextString_v count_init_val errorMessage_init_val freq_init_val isEOF_init_val)
open semanticPrimitives (Closure Conv ExnStamp Litv Recclosure Refv TypeStamp W8array sem_env stamp state store_v v)
open source_dce (Names empty_names long_names)
open source_eval_init (eval_body eval_fail init_body prelude)
open source_lift_consts (KeepValue Lift LiftFunctions LiftValues lift_mode lift_tree str_empty)
open source_to_flat (alloc_env_ref environment environment_generation_store om_tra str_sep)
open std_prelude (OPTION_TYPE)

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def namespace_nsempty_v : v := (HOL.Aux.specPick fun x => NAMESPACE_NAMESPACE_TYPE UNIT_TYPE UNIT_TYPE UNIT_TYPE «namespace».nsEmpty x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env ml_prog.empty_env (merge_env from_flatProg_env_54 init_env))
          (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
            [Con (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
              [Con (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env = write «namespace_nsempty» namespace_nsempty_v empty_env -/
def from_cakeProg_env : sem_env v :=
  write (implode (lit "namespace_nsempty")) namespace_nsempty_v ml_prog.empty_env

/- HOL4: source_to_flat_lookup_inc_v =
  Closure (merge_env from_cakeProg_env (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v3»
       (Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v3»)])
          [(Pcon (SOME (Short «None»)) [],
            Con NONE
              [Lit (IntLit 0);
               App Opapp
                 [App Opapp [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)]; Lit (IntLit 1)];
                  Var (Short «v3»)]]);
           (Pcon (SOME (Short «Some»)) [Pvar «v1»],
            Con NONE
              [Var (Short «v1»);
               App Opapp
                 [App Opapp
                    [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v2»)];
                     App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]; Var (Short «v3»)]])])) -/
def source_to_flat_lookup_inc_v : v :=
  Closure (merge_env from_cakeProg_env (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                Ident («namespace».Short (implode (lit "v2")))],
            Ident («namespace».Short (implode (lit "v3")))])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con none
              [ast.Lit (IntLit (int_of_num 0)),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        ast.Lit (IntLit (int_of_num 1))],
                    Ident («namespace».Short (implode (lit "v3")))]]),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
            Con none
              [Ident («namespace».Short (implode (lit "v1"))),
                App Opapp
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 1))]],
                    Ident («namespace».Short (implode (lit "v3")))]])]))

/- HOL4: from_cakeProg_env_0 = write «source_to_flat_lookup_inc» source_to_flat_lookup_inc_v from_cakeProg_env -/
def from_cakeProg_env_0 : sem_env v :=
  write (implode (lit "source_to_flat_lookup_inc")) source_to_flat_lookup_inc_v from_cakeProg_env

/- HOL4: namespace_nsbind_v =
  Closure (merge_env from_cakeProg_env_0 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Fun «v5»
       (Fun «v4»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v2»; Pvar «v1»],
               Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                 [Con (SOME (Short «::»)) [Con NONE [Var (Short «v3»); Var (Short «v5»)]; Var (Short «v2»)];
                  Var (Short «v1»)])]))) -/
def namespace_nsbind_v : v :=
  Closure (merge_env from_cakeProg_env_0 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v4"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      Ident («namespace».Short (implode (lit "v2")))],
                  Ident («namespace».Short (implode (lit "v1")))])])))

/- HOL4: from_cakeProg_env_1 = write «namespace_nsbind» namespace_nsbind_v from_cakeProg_env_0 -/
def from_cakeProg_env_1 : sem_env v :=
  write (implode (lit "namespace_nsbind")) namespace_nsbind_v from_cakeProg_env_0

/- HOL4: source_to_flat_alloc_tags1_v =
  Recclosure (merge_env from_cakeProg_env_1 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_alloc_tags1»,«v14»,
      Mat (Var (Short «v14»))
        [(Pcon (SOME (Short «[]»)) [],
          Con NONE [Var (Short «namespace_nsempty»); Con NONE [Con (SOME (Short «Ln»)) []; Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Short «::»)) [Pvar «v13»; Pvar «v12»],
          Mat (Var (Short «v13»))
            [(Pcon NONE [Pvar «v11»; Pvar «v10»],
              Let (SOME «v9») (App Opapp [Var (Short «source_to_flat_alloc_tags1»); Var (Short «v12»)])
                (Mat (Var (Short «v9»))
                   [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                     Mat (Var (Short «v7»))
                       [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                         Let (SOME «v4») (App Opapp [Var (Long «List» (Short «length»)); Var (Short «v10»)])
                           (Let (SOME «v3»)
                              (App Opapp
                                 [App Opapp
                                    [Var (Short «source_to_flat_lookup_inc»);
                                     If (App (Test Equal IntT) [Var (Short «v4»); Lit (IntLit 0)]) (Lit (IntLit 0))
                                       (Lit (IntLit 1))]; Var (Short «v6»)])
                              (Mat (Var (Short «v3»))
                                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                   Con NONE
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp [Var (Short «namespace_nsbind»); Var (Short «v11»)];
                                            Var (Short «v2»)]; Var (Short «v8»)];
                                      Con NONE
                                        [Var (Short «v1»);
                                         Con (SOME (Short «::»))
                                           [Con NONE [Var (Short «v2»); Var (Short «v4»)]; Var (Short «v5»)]]])])))])]))])])]
    «source_to_flat_alloc_tags1» -/
def source_to_flat_alloc_tags1_v : v :=
  Recclosure (merge_env from_cakeProg_env_1 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_alloc_tags1"), implode (lit "v14"),
        Mat (Ident («namespace».Short (implode (lit "v14"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con none
                [Ident («namespace».Short (implode (lit "namespace_nsempty"))),
                  Con none
                    [Con (some («namespace».Short (implode (lit "Ln")))) [],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
              Mat (Ident («namespace».Short (implode (lit "v13"))))
                [(Pcon none [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                    Let (some (implode (lit "v9")))
                      (App Opapp
                        [Ident («namespace».Short (implode (lit "source_to_flat_alloc_tags1"))),
                          Ident («namespace».Short (implode (lit "v12")))])
                      (Mat (Ident («namespace».Short (implode (lit "v9"))))
                        [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                            Mat (Ident («namespace».Short (implode (lit "v7"))))
                              [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                  Let (some (implode (lit "v4")))
                                    (App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "List"))
                                            («namespace».Short (implode (lit "length")))),
                                        Ident («namespace».Short (implode (lit "v10")))])
                                    (Let (some (implode (lit "v3")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_lookup_inc"))),
                                              ast.If
                                                (App (Test ast.Equal IntT)
                                                  [Ident («namespace».Short (implode (lit "v4"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (ast.Lit (IntLit (int_of_num 0))) (ast.Lit (IntLit (int_of_num 1)))],
                                          Ident («namespace».Short (implode (lit "v6")))])
                                      (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                            Con none
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                            Ident («namespace».Short (implode (lit "v11")))],
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Ident («namespace».Short (implode (lit "v8")))],
                                                Con none
                                                  [Ident («namespace».Short (implode (lit "v1"))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con none
                                                          [Ident («namespace».Short (implode (lit "v2"))),
                                                            Ident («namespace».Short (implode (lit "v4")))],
                                                        Ident («namespace».Short (implode (lit "v5")))]]])])))])]))])])]
    (implode (lit "source_to_flat_alloc_tags1"))

/- HOL4: from_cakeProg_env_2 = write «source_to_flat_alloc_tags1» source_to_flat_alloc_tags1_v from_cakeProg_env_1 -/
def from_cakeProg_env_2 : sem_env v :=
  write (implode (lit "source_to_flat_alloc_tags1")) source_to_flat_alloc_tags1_v from_cakeProg_env_1

/- HOL4: namespace_nsmap_v =
  Recclosure (merge_env from_cakeProg_env_2 (merge_env from_flatProg_env_54 init_env))
    [(«namespace_nsmap»,«v10»,
      Fun «v9»
        (Mat (Var (Short «v9»))
           [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v8»; Pvar «v7»],
             Con (SOME (Long «from_labProg» (Short «Bind_1»)))
               [App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v3»
                        (Mat (Var (Short «v3»))
                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                             Con NONE [Var (Short «v2»); App Opapp [Var (Short «v10»); Var (Short «v1»)]])])];
                   Var (Short «v8»)];
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v6»
                        (Mat (Var (Short «v6»))
                           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                             Con NONE
                               [Var (Short «v5»);
                                App Opapp
                                  [App Opapp [Var (Short «namespace_nsmap»); Var (Short «v10»)]; Var (Short «v4»)]])])];
                   Var (Short «v7»)]])]))] «namespace_nsmap» -/
def namespace_nsmap_v : v :=
  Recclosure (merge_env from_cakeProg_env_2 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "namespace_nsmap"), implode (lit "v10"),
        Fun (implode (lit "v9"))
          (Mat (Ident («namespace».Short (implode (lit "v9"))))
            [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v3"))
                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v2"))),
                                        App Opapp
                                          [Ident («namespace».Short (implode (lit "v10"))),
                                            Ident («namespace».Short (implode (lit "v1")))]])])],
                        Ident («namespace».Short (implode (lit "v8")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v6"))
                              (Mat (Ident («namespace».Short (implode (lit "v6"))))
                                [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v5"))),
                                        App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "namespace_nsmap"))),
                                                Ident («namespace».Short (implode (lit "v10")))],
                                            Ident («namespace».Short (implode (lit "v4")))]])])],
                        Ident («namespace».Short (implode (lit "v7")))]])]))]
    (implode (lit "namespace_nsmap"))

/- HOL4: from_cakeProg_env_3 = write «namespace_nsmap» namespace_nsmap_v from_cakeProg_env_2 -/
def from_cakeProg_env_3 : sem_env v :=
  write (implode (lit "namespace_nsmap")) namespace_nsmap_v from_cakeProg_env_2

/- HOL4: source_to_flat_alloc_tags_v =
  Closure (merge_env from_cakeProg_env_3 (merge_env from_flatProg_env_54 init_env)) «v9»
    (Fun «v8»
       (Let (SOME «v7»)
          (App Opapp
             [Var (Short «source_to_flat_alloc_tags1»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v8»)]])
          (Mat (Var (Short «v7»))
             [(Pcon NONE [Pvar «v6»; Pvar «v5»],
               Mat (Var (Short «v5»))
                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                   Let (SOME «v2»)
                     (Con (SOME (Short «Some»))
                        [Con NONE [Var (Short «v9»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v3»)]]])
                     (Con NONE
                        [App Opapp
                           [App Opapp
                              [Var (Short «namespace_nsmap»); Fun «v1» (Con NONE [Var (Short «v1»); Var (Short «v2»)])];
                            Var (Short «v6»)]; Var (Short «v4»)]))])]))) -/
def source_to_flat_alloc_tags_v : v :=
  Closure (merge_env from_cakeProg_env_3 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v9"))
    (Fun (implode (lit "v8"))
      (Let (some (implode (lit "v7")))
        (App Opapp
          [Ident («namespace».Short (implode (lit "source_to_flat_alloc_tags1"))),
            App Opapp
              [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                Ident («namespace».Short (implode (lit "v8")))]])
        (Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Let (some (implode (lit "v2")))
                      (Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v9"))),
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  Ident («namespace».Short (implode (lit "v3")))]]])
                      (Con none
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "namespace_nsmap"))),
                                  Fun (implode (lit "v1"))
                                    (Con none
                                      [Ident («namespace».Short (implode (lit "v1"))),
                                        Ident («namespace».Short (implode (lit "v2")))])],
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v4")))]))])])))

/- HOL4: from_cakeProg_env_4 = write «source_to_flat_alloc_tags» source_to_flat_alloc_tags_v from_cakeProg_env_3 -/
def from_cakeProg_env_4 : sem_env v :=
  write (implode (lit "source_to_flat_alloc_tags")) source_to_flat_alloc_tags_v from_cakeProg_env_3

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_to_flat_alloc_env_ref_v : v := (HOL.Aux.specPick fun x => FLATLANG_EXP_TYPE alloc_env_ref x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_4 (merge_env from_flatProg_env_54 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Con
                (some
                  («namespace».Long (implode (lit "explorerProg"))
                    («namespace».Short (implode (lit "Globalvarinit")))))
                [ast.Lit (IntLit (int_of_num 0))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Con")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con (some («namespace».Short (implode (lit "None")))) [],
                              Con (some («namespace».Short (implode (lit "[]")))) []],
                          Con (some («namespace».Short (implode (lit "[]")))) []]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
              [Con
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                Con
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Globalvarinit")))))
                  [ast.Lit (IntLit (int_of_num 0))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con
                      (some
                        («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Src")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref")))))
                              []],
                        Con (some («namespace».Short (implode (lit "::"))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Con")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con (some («namespace».Short (implode (lit "None")))) [],
                                Con (some («namespace».Short (implode (lit "[]")))) []],
                            Con (some («namespace».Short (implode (lit "[]")))) []]],
                    Con (some («namespace».Short (implode (lit "[]")))) []]]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_5 = write «source_to_flat_alloc_env_ref» source_to_flat_alloc_env_ref_v from_cakeProg_env_4 -/
def from_cakeProg_env_5 : sem_env v :=
  write (implode (lit "source_to_flat_alloc_env_ref")) source_to_flat_alloc_env_ref_v from_cakeProg_env_4

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_orphan_trace_v : v := (HOL.Aux.specPick fun x => BACKEND_COMMON_TRA_TYPE orphan_trace x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_5 (merge_env from_flatProg_env_54 init_env))
          (Con
            (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sourceloc")))))
            [ast.Lit (IntLit (int_of_num 2)), ast.Lit (IntLit (int_of_num 2)), ast.Lit (IntLit (int_of_num 1)),
              ast.Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Sourceloc")))))
              [ast.Lit (IntLit (int_of_num 2)), ast.Lit (IntLit (int_of_num 2)), ast.Lit (IntLit (int_of_num 1)),
                ast.Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_6 = write «backend_common_orphan_trace» backend_common_orphan_trace_v from_cakeProg_env_5 -/
def from_cakeProg_env_6 : sem_env v :=
  write (implode (lit "backend_common_orphan_trace")) backend_common_orphan_trace_v from_cakeProg_env_5

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_to_flat_om_tra_v : v := (HOL.Aux.specPick fun x => BACKEND_COMMON_TRA_TYPE om_tra x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_6 (merge_env from_flatProg_env_54 init_env))
          (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons")))))
            [Ident («namespace».Short (implode (lit "backend_common_orphan_trace"))),
              ast.Lit (IntLit (int_of_num 1))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Cons")))))
              [Ident («namespace».Short (implode (lit "backend_common_orphan_trace"))),
                ast.Lit (IntLit (int_of_num 1))]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_7 = write «source_to_flat_om_tra» source_to_flat_om_tra_v from_cakeProg_env_6 -/
def from_cakeProg_env_7 : sem_env v :=
  write (implode (lit "source_to_flat_om_tra")) source_to_flat_om_tra_v from_cakeProg_env_6

/- HOL4: source_to_flat_glob_alloc_v =
  Closure (merge_env from_cakeProg_env_7 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «explorerProg» (Short «Let»)))
          [Var (Short «source_to_flat_om_tra»); Con (SOME (Short «None»)) [];
           Con (SOME (Long «explorerProg» (Short «App»)))
             [Var (Short «source_to_flat_om_tra»);
              Con (SOME (Long «explorerProg» (Short «Globalvaralloc»)))
                [Let (SOME «k»)
                   (App (Arith Sub IntT)
                      [App Opapp
                         [Var (Long «from_labProg» (Short «source_to_flat_recordtypenext_indicesseldefvidx»));
                          Var (Short «v2»)];
                       App Opapp
                         [Var (Long «from_labProg» (Short «source_to_flat_recordtypenext_indicesseldefvidx»));
                          App Opapp
                            [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefnext»));
                             Var (Short «v1»)]]])
                   (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0))
                      (Var (Short «k»)))]; Con (SOME (Short «[]»)) []];
           Con (SOME (Long «explorerProg» (Short «Con»)))
             [Var (Short «source_to_flat_om_tra»); Con (SOME (Short «None»)) []; Con (SOME (Short «[]»)) []]])) -/
def source_to_flat_glob_alloc_v : v :=
  Closure (merge_env from_cakeProg_env_7 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
        [Ident («namespace».Short (implode (lit "source_to_flat_om_tra"))),
          Con (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
            [Ident («namespace».Short (implode (lit "source_to_flat_om_tra"))),
              Con
                (some
                  («namespace».Long (implode (lit "explorerProg"))
                    («namespace».Short (implode (lit "Globalvaralloc")))))
                [Let (some (implode (lit "k")))
                    (App (Arith ast.Sub IntT)
                      [App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "source_to_flat_recordtypenext_indicesseldefvidx")))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "source_to_flat_recordtypenext_indicesseldefvidx")))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefnext")))),
                                Ident («namespace».Short (implode (lit "v1")))]]])
                    (ast.If
                      (App (Test (Compare Lt) IntT)
                        [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                      (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k")))))],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
            [Ident («namespace».Short (implode (lit "source_to_flat_om_tra"))),
              Con (some («namespace».Short (implode (lit "None")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []]]))

/- HOL4: from_cakeProg_env_8 = write «source_to_flat_glob_alloc» source_to_flat_glob_alloc_v from_cakeProg_env_7 -/
def from_cakeProg_env_8 : sem_env v :=
  write (implode (lit "source_to_flat_glob_alloc")) source_to_flat_glob_alloc_v from_cakeProg_env_7

/- HOL4: from_cakeProg_env_9 =
  write_cons «Recordtypeenvironment_generation_store» (3,TypeStamp «Recordtypeenvironment_generation_store» 158 0)
    from_cakeProg_env_8 -/
def from_cakeProg_env_9 : sem_env v :=
  write_cons (implode (lit "Recordtypeenvironment_generation_store"))
    (3, TypeStamp (implode (lit "Recordtypeenvironment_generation_store")) 158 0) from_cakeProg_env_8

/- HOL4: source_to_flat_recordtypeenvironment_generation_storeseldefnext_v =
  Closure (merge_env from_cakeProg_env_9 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeenvironment_generation_store»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v3»))]) -/
def source_to_flat_recordtypeenvironment_generation_storeseldefnext_v : v :=
  Closure (merge_env from_cakeProg_env_9 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v3"))))])

/- HOL4: from_cakeProg_env_10 =
  write «source_to_flat_recordtypeenvironment_generation_storeseldefnext»
    source_to_flat_recordtypeenvironment_generation_storeseldefnext_v from_cakeProg_env_9 -/
def from_cakeProg_env_10 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_generation_storeseldefnext"))
    source_to_flat_recordtypeenvironment_generation_storeseldefnext_v from_cakeProg_env_9

/- HOL4: source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v =
  Closure (merge_env from_cakeProg_env_10 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeenvironment_generation_store»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v2»))]) -/
def source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v : v :=
  Closure (merge_env from_cakeProg_env_10 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v2"))))])

/- HOL4: from_cakeProg_env_11 =
  write «source_to_flat_recordtypeenvironment_generation_storeseldefgeneration»
    source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v from_cakeProg_env_10 -/
def from_cakeProg_env_11 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_generation_storeseldefgeneration"))
    source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_v from_cakeProg_env_10

/- HOL4: source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v =
  Closure (merge_env from_cakeProg_env_11 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Recordtypeenvironment_generation_store»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],Var (Short «v1»))]) -/
def source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v : v :=
  Closure (merge_env from_cakeProg_env_11 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1"))))])

/- HOL4: from_cakeProg_env_12 =
  write «source_to_flat_recordtypeenvironment_generation_storeseldefenvs»
    source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v from_cakeProg_env_11 -/
def from_cakeProg_env_12 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_generation_storeseldefenvs"))
    source_to_flat_recordtypeenvironment_generation_storeseldefenvs_v from_cakeProg_env_11

/- HOL4: source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v =
  Closure (merge_env from_cakeProg_env_12 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeenvironment_generation_store»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeenvironment_generation_store»))
              [App Opapp [Var (Short «v4»); Var (Short «v3»)]; Var (Short «v2»); Var (Short «v1»)])])) -/
def source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v : v :=
  Closure (merge_env from_cakeProg_env_12 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
              [App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v3")))],
                Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_cakeProg_env_13 =
  write «source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd»
    source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v from_cakeProg_env_12 -/
def from_cakeProg_env_13 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd"))
    source_to_flat_recordtypeenvironment_generation_storeseldefnext_fupd_v from_cakeProg_env_12

/- HOL4: source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v =
  Closure (merge_env from_cakeProg_env_13 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeenvironment_generation_store»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeenvironment_generation_store»))
              [Var (Short «v3»); App Opapp [Var (Short «v4»); Var (Short «v2»)]; Var (Short «v1»)])])) -/
def source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v : v :=
  Closure (merge_env from_cakeProg_env_13 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
              [Ident («namespace».Short (implode (lit "v3"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))],
                Ident («namespace».Short (implode (lit "v1")))])]))

/- HOL4: from_cakeProg_env_14 =
  write «source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd»
    source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v from_cakeProg_env_13 -/
def from_cakeProg_env_14 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd"))
    source_to_flat_recordtypeenvironment_generation_storeseldefgeneration_fupd_v from_cakeProg_env_13

/- HOL4: source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v =
  Closure (merge_env from_cakeProg_env_14 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v5»
       (Mat (Var (Short «v5»))
          [(Pcon (SOME (Short «Recordtypeenvironment_generation_store»)) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Short «Recordtypeenvironment_generation_store»))
              [Var (Short «v3»); Var (Short «v2»); App Opapp [Var (Short «v4»); Var (Short «v1»)]])])) -/
def source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v : v :=
  Closure (merge_env from_cakeProg_env_14 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v5"))))
        [(Pcon (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
              [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v2"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v1")))]])]))

/- HOL4: from_cakeProg_env_15 =
  write «source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd»
    source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v from_cakeProg_env_14 -/
def from_cakeProg_env_15 : sem_env v :=
  write (implode (lit "source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd"))
    source_to_flat_recordtypeenvironment_generation_storeseldefenvs_fupd_v from_cakeProg_env_14

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_to_flat_empty_env_v : v := (HOL.Aux.specPick fun x => SOURCE_TO_FLAT_ENVIRONMENT_TYPE source_to_flat.empty_env x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_15 (merge_env from_flatProg_env_54 init_env))
          (Con
            (some
              («namespace».Long (implode (lit "from_labProg"))
                («namespace».Short (implode (lit "Recordtypeenvironment")))))
            [Ident («namespace».Short (implode (lit "namespace_nsempty"))),
              Ident («namespace».Short (implode (lit "namespace_nsempty")))])
          (build_state (APPEND refs refs') po') x ∧
        (no_change_refs
            (Con
              (some
                («namespace».Long (implode (lit "from_labProg"))
                  («namespace».Short (implode (lit "Recordtypeenvironment")))))
              [Ident («namespace».Short (implode (lit "namespace_nsempty"))),
                Ident («namespace».Short (implode (lit "namespace_nsempty")))]) →
          refs' = [])).val

/- HOL4: from_cakeProg_env_16 = write «source_to_flat_empty_env» source_to_flat_empty_env_v from_cakeProg_env_15 -/
def from_cakeProg_env_16 : sem_env v :=
  write (implode (lit "source_to_flat_empty_env")) source_to_flat_empty_env_v from_cakeProg_env_15

/- HOL4: source_to_flat_simple_dlet_v =
  Closure (merge_env from_cakeProg_env_16 (merge_env from_flatProg_env_54 init_env)) «v43»
    (Fun «v42»
       (Mat (Var (Short «v43»))
          [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v33»],
            Mat (Var (Short «v42»))
              [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v7»],
                Con (SOME (Short «Some»)) [Con NONE [Var (Short «v33»); Var (Short «v7»)]]);
               (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v11»; Pvar «v10»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v14»; Pvar «v13»; Pvar «v12»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v17»; Pvar «v16»; Pvar «v15»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v19»; Pvar «v18»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v24»; Pvar «v23»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v26»; Pvar «v25»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v28»; Pvar «v27»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v30»; Pvar «v29»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v32»; Pvar «v31»],Con (SOME (Short «None»)) [])]);
           (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v34»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v36»; Pvar «v35»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v37»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v39»; Pvar «v38»],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v41»; Pvar «v40»],Con (SOME (Short «None»)) [])])) -/
def source_to_flat_simple_dlet_v : v :=
  Closure (merge_env from_cakeProg_env_16 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v43"))
    (Fun (implode (lit "v42"))
      (Mat (Ident («namespace».Short (implode (lit "v43"))))
        [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
              [Pvar (implode (lit "v33"))],
            Mat (Ident («namespace».Short (implode (lit "v42"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v7"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v33"))),
                          Ident («namespace».Short (implode (lit "v7")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v14")), Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v17")), Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v32")), Pvar (implode (lit "v31"))],
                  Con (some («namespace».Short (implode (lit "None")))) [])]),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
              [Pvar (implode (lit "v34"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
              [Pvar (implode (lit "v37"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
              [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
              [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
            Con (some («namespace».Short (implode (lit "None")))) [])]))

/- HOL4: from_cakeProg_env_17 = write «source_to_flat_simple_dlet» source_to_flat_simple_dlet_v from_cakeProg_env_16 -/
def from_cakeProg_env_17 : sem_env v :=
  write (implode (lit "source_to_flat_simple_dlet")) source_to_flat_simple_dlet_v from_cakeProg_env_16

/- HOL4: ast_pat_bindings_v =
  Recclosure (merge_env from_cakeProg_env_17 (merge_env from_flatProg_env_54 init_env))
    [(«ast_pat_bindings»,«v10»,
      Mat (Var (Short «v10»))
        [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
          App Opapp [Var (Short «ast_pats_bindings»); Var (Short «v3»)]);
         (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
          App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v5»)]);
         (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
          App ListAppend
            [App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v7»)];
             Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
          App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v9»)])]);
     («ast_pats_bindings»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «ast_pats_bindings»); Var (Short «v1»)];
             App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v2»)]])])] «ast_pat_bindings» -/
def ast_pat_bindings_v : v :=
  Recclosure (merge_env from_cakeProg_env_17 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "ast_pat_bindings"), implode (lit "v10"),
        Mat (Ident («namespace».Short (implode (lit "v10"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "ast_pats_bindings"))),
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v5"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                  Ident («namespace».Short (implode (lit "v5")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                  Ident («namespace».Short (implode (lit "v9")))])]),
      (implode (lit "ast_pats_bindings"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_pats_bindings"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "ast_pat_bindings"))

/- HOL4: ast_pats_bindings_v =
  Recclosure (merge_env from_cakeProg_env_17 (merge_env from_flatProg_env_54 init_env))
    [(«ast_pat_bindings»,«v10»,
      Mat (Var (Short «v10»))
        [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
          App Opapp [Var (Short «ast_pats_bindings»); Var (Short «v3»)]);
         (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v5»],
          App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v5»)]);
         (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v7»; Pvar «v6»],
          App ListAppend
            [App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v7»)];
             Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v9»; Pvar «v8»],
          App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v9»)])]);
     («ast_pats_bindings»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «ast_pats_bindings»); Var (Short «v1»)];
             App Opapp [Var (Short «ast_pat_bindings»); Var (Short «v2»)]])])] «ast_pats_bindings» -/
def ast_pats_bindings_v : v :=
  Recclosure (merge_env from_cakeProg_env_17 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "ast_pat_bindings"), implode (lit "v10"),
        Mat (Ident («namespace».Short (implode (lit "v10"))))
          [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "ast_pats_bindings"))),
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v5"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                  Ident («namespace».Short (implode (lit "v5")))]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v7")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                  Ident («namespace».Short (implode (lit "v9")))])]),
      (implode (lit "ast_pats_bindings"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "ast_pats_bindings"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "ast_pats_bindings"))

/- HOL4: from_cakeProg_env_18 =
  write «ast_pat_bindings» ast_pat_bindings_v (write «ast_pats_bindings» ast_pats_bindings_v from_cakeProg_env_17) -/
def from_cakeProg_env_18 : sem_env v :=
  write (implode (lit "ast_pat_bindings")) ast_pat_bindings_v
    (write (implode (lit "ast_pats_bindings")) ast_pats_bindings_v from_cakeProg_env_17)

/- HOL4: source_to_flat_type_group_id_type_v =
  Closure (merge_env from_cakeProg_env_18 (merge_env from_flatProg_env_54 init_env)) «v7»
    (Mat (Var (Short «v7»))
       [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Short «Some»)) [Pvar «v6»],
         Mat (Var (Short «v6»))
           [(Pcon NONE [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v4»))
               [(Pcon (SOME (Short «None»)) [],
                 Con (SOME (Short «Some»)) [Con NONE [Var (Short «v5»); Con (SOME (Short «None»)) []]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     Con (SOME (Short «Some»))
                       [Con NONE [Var (Short «v5»); Con (SOME (Short «Some»)) [Var (Short «v2»)]]])])])])]) -/
def source_to_flat_type_group_id_type_v : v :=
  Closure (merge_env from_cakeProg_env_18 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v7"))
    (Mat (Ident («namespace».Short (implode (lit "v7"))))
      [(Pcon (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
          Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v4"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      Con (some («namespace».Short (implode (lit "Some"))))
                        [Con none
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Con (some («namespace».Short (implode (lit "None")))) []]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Ident («namespace».Short (implode (lit "v2")))]]])])])])])

/- HOL4: from_cakeProg_env_19 =
  write «source_to_flat_type_group_id_type» source_to_flat_type_group_id_type_v from_cakeProg_env_18 -/
def from_cakeProg_env_19 : sem_env v :=
  write (implode (lit "source_to_flat_type_group_id_type")) source_to_flat_type_group_id_type_v from_cakeProg_env_18

/- HOL4: namespace_nslookup_v =
  Recclosure (merge_env from_cakeProg_env_19 (merge_env from_flatProg_env_54 init_env))
    [(«namespace_nslookup»,«v8»,
      Fun «v7»
        (Mat (Var (Short «v8»))
           [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v6»; Pvar «v5»],
             Mat (Var (Short «v7»))
               [(Pcon (SOME (Long «Ast» (Short «Short»))) [Pvar «v1»],
                 App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v6»)]; Var (Short «v1»)]);
                (Pcon (SOME (Long «Ast» (Short «Long»))) [Pvar «v4»; Pvar «v3»],
                 Mat (App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v5»)]; Var (Short «v4»)])
                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Some»)) [Pvar «v2»],
                     App Opapp [App Opapp [Var (Short «namespace_nslookup»); Var (Short «v2»)]; Var (Short «v3»)])])])]))]
    «namespace_nslookup» -/
def namespace_nslookup_v : v :=
  Recclosure (merge_env from_cakeProg_env_19 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "namespace_nslookup"), implode (lit "v8"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v7"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Short")))))
                        [Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "Alist")) («namespace».Short (implode (lit "lookup")))),
                              Ident («namespace».Short (implode (lit "v6")))],
                          Ident («namespace».Short (implode (lit "v1")))]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Long")))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "Alist"))
                                    («namespace».Short (implode (lit "lookup")))),
                                Ident («namespace».Short (implode (lit "v5")))],
                            Ident («namespace».Short (implode (lit "v4")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v3")))])])])]))]
    (implode (lit "namespace_nslookup"))

/- HOL4: from_cakeProg_env_20 = write «namespace_nslookup» namespace_nslookup_v from_cakeProg_env_19 -/
def from_cakeProg_env_20 : sem_env v :=
  write (implode (lit "namespace_nslookup")) namespace_nslookup_v from_cakeProg_env_19

/- HOL4: source_to_flat_compile_var_v =
  Closure (merge_env from_cakeProg_env_20 (merge_env from_flatProg_env_54 init_env)) «v7»
    (Fun «v6»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Long «from_labProg» (Short «Glob»))) [Pvar «v3»; Pvar «v2»; Pvar «v1»],
            Con (SOME (Long «explorerProg» (Short «App»)))
              [Var (Short «v7»); Con (SOME (Long «explorerProg» (Short «Globalvarlookup»))) [Var (Short «v2»)];
               Con (SOME (Short «[]»)) []]);
           (Pcon (SOME (Long «from_labProg» (Short «Local»))) [Pvar «v5»; Pvar «v4»],
            Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v7»); Var (Short «v4»)])])) -/
def source_to_flat_compile_var_v : v :=
  Closure (merge_env from_cakeProg_env_20 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v6"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Glob")))))
              [Pvar (implode (lit "v3")), Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
              [Ident («namespace».Short (implode (lit "v7"))),
                Con
                  (some
                    («namespace».Long (implode (lit "explorerProg"))
                      («namespace».Short (implode (lit "Globalvarlookup")))))
                  [Ident («namespace».Short (implode (lit "v2")))],
                Con (some («namespace».Short (implode (lit "[]")))) []]),
          (Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Local")))))
              [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
            Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
              [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v4")))])]))

/- HOL4: from_cakeProg_env_21 = write «source_to_flat_compile_var» source_to_flat_compile_var_v from_cakeProg_env_20 -/
def from_cakeProg_env_21 : sem_env v :=
  write (implode (lit "source_to_flat_compile_var")) source_to_flat_compile_var_v from_cakeProg_env_20

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def source_to_flat_str_sep_v : v := (HOL.Aux.specPick fun x => STRING_TYPE str_sep x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_21 (merge_env from_flatProg_env_54 init_env))
          (ast.Lit (StrLit (implode (lit "_")))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (ast.Lit (StrLit (implode (lit "_")))) → refs' = [])).val

/- HOL4: from_cakeProg_env_22 = write «source_to_flat_str_sep» source_to_flat_str_sep_v from_cakeProg_env_21 -/
def from_cakeProg_env_22 : sem_env v :=
  write (implode (lit "source_to_flat_str_sep")) source_to_flat_str_sep_v from_cakeProg_env_21

/- HOL4: source_to_flat_join_all_names_aux_v =
  Recclosure (merge_env from_cakeProg_env_22 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_join_all_names_aux»,«v5»,
      Fun «v6»
        (Mat (Var (Short «v5»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v6»));
            (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
             Mat (Var (Short «v6»))
               [(Pcon (SOME (Short «[]»)) [],
                 App Opapp
                   [App Opapp [Var (Short «source_to_flat_join_all_names_aux»); Var (Short «v3»)];
                    Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v6»)]]);
                (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                 App Opapp
                   [App Opapp [Var (Short «source_to_flat_join_all_names_aux»); Var (Short «v3»)];
                    Con (SOME (Short «::»))
                      [Var (Short «v4»);
                       Con (SOME (Short «::»)) [Var (Short «source_to_flat_str_sep»); Var (Short «v6»)]]])])]))]
    «source_to_flat_join_all_names_aux» -/
def source_to_flat_join_all_names_aux_v : v :=
  Recclosure (merge_env from_cakeProg_env_22 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_join_all_names_aux"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v5"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v6")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names_aux"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Ident («namespace».Short (implode (lit "v6")))]]),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names_aux"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "source_to_flat_str_sep"))),
                                  Ident («namespace».Short (implode (lit "v6")))]]])])]))]
    (implode (lit "source_to_flat_join_all_names_aux"))

/- HOL4: from_cakeProg_env_23 =
  write «source_to_flat_join_all_names_aux» source_to_flat_join_all_names_aux_v from_cakeProg_env_22 -/
def from_cakeProg_env_23 : sem_env v :=
  write (implode (lit "source_to_flat_join_all_names_aux")) source_to_flat_join_all_names_aux_v from_cakeProg_env_22

/- HOL4: source_to_flat_join_all_names_v =
  Closure (merge_env from_cakeProg_env_23 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Mat (Var (Short «v5»))
       [(Pcon (SOME (Short «[]»)) [],
         App Strcat
           [App Opapp
              [App Opapp [Var (Short «source_to_flat_join_all_names_aux»); Var (Short «v5»)];
               Con (SOME (Short «[]»)) []]]);
        (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
         Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Var (Short «v4»));
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App Strcat
               [App Opapp
                  [App Opapp [Var (Short «source_to_flat_join_all_names_aux»); Var (Short «v5»)];
                   Con (SOME (Short «[]»)) []]])])]) -/
def source_to_flat_join_all_names_v : v :=
  Closure (merge_env from_cakeProg_env_23 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Mat (Ident («namespace».Short (implode (lit "v5"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          App Strcat
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names_aux"))),
                      Ident («namespace».Short (implode (lit "v5")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [], Ident («namespace».Short (implode (lit "v4")))),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Strcat
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names_aux"))),
                            Ident («namespace».Short (implode (lit "v5")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]])])])

/- HOL4: from_cakeProg_env_24 =
  write «source_to_flat_join_all_names» source_to_flat_join_all_names_v from_cakeProg_env_23 -/
def from_cakeProg_env_24 : sem_env v :=
  write (implode (lit "source_to_flat_join_all_names")) source_to_flat_join_all_names_v from_cakeProg_env_23

/- HOL4: source_to_flat_dest_prim_call_v =
  Recclosure (merge_env from_cakeProg_env_24 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_dest_prim_call»,«v48»,
      Fun «v49»
        (Fun «v50»
           (Mat (Var (Short «v50»))
              [(Pcon (SOME (Long «Ast» (Short «Raise»))) [Pvar «v1»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Handle»))) [Pvar «v3»; Pvar «v2»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Lit»))) [Pvar «v4»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Con»))) [Pvar «v6»; Pvar «v5»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Ident»))) [Pvar «v16»],
                Mat
                  (App Opapp
                     [App Opapp
                        [Var (Short «namespace_nslookup»);
                         App Opapp
                           [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefv»));
                            Var (Short «v48»)]]; Var (Short «v16»)])
                  [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «Some»)) [Pvar «v15»],
                    Mat (Var (Short «v15»))
                      [(Pcon (SOME (Long «from_labProg» (Short «Glob»))) [Pvar «v12»; Pvar «v11»; Pvar «v10»],
                        Mat (Var (Short «v10»))
                          [(Pcon (SOME (Long «from_labProg» (Short «Noinfo»))) [],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Long «from_labProg» (Short «Infolit»))) [Pvar «v7»],Con (SOME (Short «None»)) []);
                           (Pcon (SOME (Long «from_labProg» (Short «Infoprim»))) [Pvar «v9»; Pvar «v8»],
                            If (App (Test Equal IntT) [Var (Short «v9»); Var (Short «v49»)])
                              (Con (SOME (Short «Some»)) [Con NONE [Var (Short «v8»); Var (Short «v9»)]])
                              (Con (SOME (Short «None»)) []))]);
                       (Pcon (SOME (Long «from_labProg» (Short «Local»))) [Pvar «v14»; Pvar «v13»],
                        Con (SOME (Short «None»)) [])])]);
               (Pcon (SOME (Long «Ast» (Short «Fun»))) [Pvar «v18»; Pvar «v17»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «App»))) [Pvar «v26»; Pvar «v25»],
                Mat (Var (Short «v25»))
                  [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                   (Pcon (SOME (Short «::»)) [Pvar «v24»; Pvar «v23»],
                    Mat (Var (Short «v23»))
                      [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                       (Pcon (SOME (Short «::»)) [Pvar «v22»; Pvar «v21»],
                        Mat (Var (Short «v21»))
                          [(Pcon (SOME (Short «[]»)) [],
                            If
                              (Log Andalso
                                 (App Equality [Var (Short «v26»); Con (SOME (Long «Ast» (Short «Opapp»))) []])
                                 (App (Test (Compare Lt) IntT) [Var (Short «v49»); Lit (IntLit 3)]))
                              (App Opapp
                                 [App Opapp
                                    [App Opapp [Var (Short «source_to_flat_dest_prim_call»); Var (Short «v48»)];
                                     App (Arith Add IntT) [Var (Short «v49»); Lit (IntLit 1)]]; Var (Short «v24»)])
                              (Con (SOME (Short «None»)) []));
                           (Pcon (SOME (Short «::»)) [Pvar «v20»; Pvar «v19»],Con (SOME (Short «None»)) [])])])]);
               (Pcon (SOME (Long «Ast» (Short «Log»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «If»))) [Pvar «v32»; Pvar «v31»; Pvar «v30»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Mat»))) [Pvar «v34»; Pvar «v33»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Let»))) [Pvar «v37»; Pvar «v36»; Pvar «v35»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Letrec»))) [Pvar «v39»; Pvar «v38»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Tannot»))) [Pvar «v41»; Pvar «v40»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Lannot»))) [Pvar «v43»; Pvar «v42»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Open»))) [Pvar «v45»; Pvar «v44»],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Long «Ast» (Short «Assert»))) [Pvar «v47»; Pvar «v46»],Con (SOME (Short «None»)) [])])))]
    «source_to_flat_dest_prim_call» -/
def source_to_flat_dest_prim_call_v : v :=
  Recclosure (merge_env from_cakeProg_env_24 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_dest_prim_call"), implode (lit "v48"),
        Fun (implode (lit "v49"))
          (Fun (implode (lit "v50"))
            (Mat (Ident («namespace».Short (implode (lit "v50"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v16"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                Ident («namespace».Short (implode (lit "v48")))]],
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Glob")))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Mat (Ident («namespace».Short (implode (lit "v10"))))
                                [(Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Noinfo")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infolit")))))
                                      [Pvar (implode (lit "v7"))],
                                    Con (some («namespace».Short (implode (lit "None")))) []),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infoprim")))))
                                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                    ast.If
                                      (App (Test ast.Equal IntT)
                                        [Ident («namespace».Short (implode (lit "v9"))),
                                          Ident («namespace».Short (implode (lit "v49")))])
                                      (Con (some («namespace».Short (implode (lit "Some"))))
                                        [Con none
                                            [Ident («namespace».Short (implode (lit "v8"))),
                                              Ident («namespace».Short (implode (lit "v9")))]])
                                      (Con (some («namespace».Short (implode (lit "None")))) []))]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Local")))))
                                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              Con (some («namespace».Short (implode (lit "None")))) [])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                  Mat (Ident («namespace».Short (implode (lit "v25"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                        Mat (Ident («namespace».Short (implode (lit "v23"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "None")))) []),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                              Mat (Ident («namespace».Short (implode (lit "v21"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    ast.If
                                      (Log Andalso
                                        (App Equality
                                          [Ident («namespace».Short (implode (lit "v26"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "Ast"))
                                                  («namespace».Short (implode (lit "Opapp")))))
                                              []])
                                        (App (Test (Compare Lt) IntT)
                                          [Ident («namespace».Short (implode (lit "v49"))),
                                            ast.Lit (IntLit (int_of_num 3))]))
                                      (App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "source_to_flat_dest_prim_call"))),
                                                  Ident («namespace».Short (implode (lit "v48")))],
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v49"))),
                                                  ast.Lit (IntLit (int_of_num 1))]],
                                          Ident («namespace».Short (implode (lit "v24")))])
                                      (Con (some («namespace».Short (implode (lit "None")))) [])),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v20")), Pvar (implode (lit "v19"))],
                                    Con (some («namespace».Short (implode (lit "None")))) [])])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v43")), Pvar (implode (lit "v42"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                  Con (some («namespace».Short (implode (lit "None")))) [])])))]
    (implode (lit "source_to_flat_dest_prim_call"))

/- HOL4: from_cakeProg_env_25 =
  write «source_to_flat_dest_prim_call» source_to_flat_dest_prim_call_v from_cakeProg_env_24 -/
def from_cakeProg_env_25 : sem_env v :=
  write (implode (lit "source_to_flat_dest_prim_call")) source_to_flat_dest_prim_call_v from_cakeProg_env_24

/- HOL4: source_to_flat_dest_inline_v =
  Closure (merge_env from_cakeProg_env_25 (merge_env from_flatProg_env_54 init_env)) «v7»
    (Fun «v9»
       (Fun «v8»
          (If (App Equality [Var (Short «v9»); Con (SOME (Long «Ast» (Short «Opapp»))) []])
             (Mat (Var (Short «v8»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
                  Mat (Var (Short «v5»))
                    [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                     (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                      Mat (Var (Short «v3»))
                        [(Pcon (SOME (Short «[]»)) [],
                          App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «source_to_flat_dest_prim_call»); Var (Short «v7»)];
                                Lit (IntLit 1)]; Var (Short «v6»)]);
                         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) [])])])])
             (Con (SOME (Short «None»)) [])))) -/
def source_to_flat_dest_inline_v : v :=
  Closure (merge_env from_cakeProg_env_25 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v8"))
        (ast.If
          (App Equality
            [Ident («namespace».Short (implode (lit "v9"))),
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) []])
          (Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_dest_prim_call"))),
                                        Ident («namespace».Short (implode (lit "v7")))],
                                    ast.Lit (IntLit (int_of_num 1))],
                                Ident («namespace».Short (implode (lit "v6")))]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            Con (some («namespace».Short (implode (lit "None")))) [])])])])
          (Con (some («namespace».Short (implode (lit "None")))) []))))

/- HOL4: from_cakeProg_env_26 = write «source_to_flat_dest_inline» source_to_flat_dest_inline_v from_cakeProg_env_25 -/
def from_cakeProg_env_26 : sem_env v :=
  write (implode (lit "source_to_flat_dest_inline")) source_to_flat_dest_inline_v from_cakeProg_env_25

/- HOL4: source_to_flat_astop_to_flatop_v =
  Closure (merge_env from_cakeProg_env_26 (merge_env from_flatProg_env_54 init_env)) «v11»
    (Mat (Var (Short «v11»))
       [(Pcon (SOME (Long «Ast» (Short «Arith»))) [Pvar «v2»; Pvar «v1»],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindexarith»))) [Pvar «v3»],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Unsafeindextest»))) [Pvar «v4»],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Fromto»))) [Pvar «v6»; Pvar «v5»],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Equality»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Polycompare»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Ptreq»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Test»))) [Pvar «v8»; Pvar «v7»],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Opapp»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Opassign»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Opref»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Opderef»))) [],Con (SOME (Long «explorerProg» (Short «El»))) [Lit (IntLit 0)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8alloc»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8length»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scaneq»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8scanneq»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copystrstr»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copystraw8»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8str»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyaw8aw8»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecvec»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyvecarr»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrvec»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Copyarrarr»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Xoraw8str_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Implode»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Explode»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Strlen»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Strscaneq»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Strscanneq»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Strcat»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Vfromlist»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Vlength»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aalloc»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocempty»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aallocfixed»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Asub»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Alength»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Strsub_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Vsub_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Asub_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aupdate_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8sub_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8update_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8subbit_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Aw8updatebit_unsafe»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Thunkop»))) [Pvar «v9»],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Listappend»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Configgc»))) [],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Ffi»))) [Pvar «v10»],
         Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Eval»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)]);
        (Pcon (SOME (Long «Ast» (Short «Env_id»))) [],Con (SOME (Long «explorerProg» (Short «Src»))) [Var (Short «v11»)])]) -/
def source_to_flat_astop_to_flatop_v : v :=
  Closure (merge_env from_cakeProg_env_26 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v11"))
    (Mat (Ident («namespace».Short (implode (lit "v11"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Arith")))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindexarith")))))
            [Pvar (implode (lit "v3"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Unsafeindextest")))))
            [Pvar (implode (lit "v4"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fromto")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Polycompare"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Test")))))
            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opref"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opderef"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El")))))
            [ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8alloc"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8length"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scaneq"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8scanneq"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystrstr"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copystraw8"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8str"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyaw8aw8"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecvec"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyvecarr"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrvec"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Copyarrarr"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Xoraw8str_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Implode"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Explode"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlen"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscaneq"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strscanneq"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strcat"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vfromlist"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vlength"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aalloc"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocempty"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocfixed"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Alength"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strsub_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Vsub_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Asub_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aupdate_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8sub_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8update_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8subbit_unsafe"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aw8updatebit_unsafe")))))
            [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Thunkop")))))
            [Pvar (implode (lit "v9"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Listappend"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Configgc"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ffi")))))
            [Pvar (implode (lit "v10"))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Env_id"))))) [],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Ident («namespace».Short (implode (lit "v11")))])])

/- HOL4: from_cakeProg_env_27 =
  write «source_to_flat_astop_to_flatop» source_to_flat_astop_to_flatop_v from_cakeProg_env_26 -/
def from_cakeProg_env_27 : sem_env v :=
  write (implode (lit "source_to_flat_astop_to_flatop")) source_to_flat_astop_to_flatop_v from_cakeProg_env_26

/- HOL4: source_to_flat_tick_n_v =
  Recclosure (merge_env from_cakeProg_env_27 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_tick_n»,«v2»,
      Fun «v1»
        (If (App (Test Equal IntT) [Var (Short «v2»); Lit (IntLit 0)]) (Var (Short «v1»))
           (Con (SOME (Long «explorerProg» (Short «Tick»)))
              [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
               App Opapp
                 [App Opapp
                    [Var (Short «source_to_flat_tick_n»); App (Arith Sub IntT) [Var (Short «v2»); Lit (IntLit 1)]];
                  Var (Short «v1»)]])))] «source_to_flat_tick_n» -/
def source_to_flat_tick_n_v : v :=
  Recclosure (merge_env from_cakeProg_env_27 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_tick_n"), implode (lit "v2"),
        Fun (implode (lit "v1"))
          (ast.If
            (App (Test ast.Equal IntT)
              [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 0))])
            (Ident («namespace».Short (implode (lit "v1"))))
            (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
              [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                  [],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_to_flat_tick_n"))),
                        App (Arith ast.Sub IntT)
                          [Ident («namespace».Short (implode (lit "v2"))), ast.Lit (IntLit (int_of_num 1))]],
                    Ident («namespace».Short (implode (lit "v1")))]])))]
    (implode (lit "source_to_flat_tick_n"))

/- HOL4: from_cakeProg_env_28 = write «source_to_flat_tick_n» source_to_flat_tick_n_v from_cakeProg_env_27 -/
def from_cakeProg_env_28 : sem_env v :=
  write (implode (lit "source_to_flat_tick_n")) source_to_flat_tick_n_v from_cakeProg_env_27

/- HOL4: source_to_flat_dest_call_v =
  Closure (merge_env from_cakeProg_env_28 (merge_env from_flatProg_env_54 init_env)) «v41»
    (Mat (Var (Short «v41»))
       [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v7»; Pvar «v6»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v12»; Pvar «v11»],Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v24»; Pvar «v23»; Pvar «v22»],
         Mat (Var (Short «v22»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v21»; Pvar «v20»],
             Mat (Var (Short «v20»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «v19»; Pvar «v18»],
                 Mat (Var (Short «v18»))
                   [(Pcon (SOME (Short «[]»)) [],
                     Con (SOME (Short «Some»)) [Con NONE [Var (Short «v21»); Var (Short «v19»)]]);
                    (Pcon (SOME (Short «::»)) [Pvar «v17»; Pvar «v16»],Con (SOME (Short «None»)) [])])])]);
        (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v28»; Pvar «v27»; Pvar «v26»; Pvar «v25»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v31»; Pvar «v30»; Pvar «v29»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v35»; Pvar «v34»; Pvar «v33»; Pvar «v32»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v38»; Pvar «v37»; Pvar «v36»],
         Con (SOME (Short «None»)) []);
        (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v40»; Pvar «v39»],Con (SOME (Short «None»)) [])]) -/
def source_to_flat_dest_call_v : v :=
  Closure (merge_env from_cakeProg_env_28 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v41"))
    (Mat (Ident («namespace».Short (implode (lit "v41"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
          Mat (Ident («namespace».Short (implode (lit "v22"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "None")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                Mat (Ident («namespace».Short (implode (lit "v20"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con (some («namespace».Short (implode (lit "None")))) []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                      Mat (Ident («namespace».Short (implode (lit "v18"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v21"))),
                                    Ident («namespace».Short (implode (lit "v19")))]]),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
                            Con (some («namespace».Short (implode (lit "None")))) [])])])]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v28")), Pvar (implode (lit "v27")), Pvar (implode (lit "v26")),
              Pvar (implode (lit "v25"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v31")), Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33")),
              Pvar (implode (lit "v32"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v38")), Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
          Con (some («namespace».Short (implode (lit "None")))) []),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
            [Pvar (implode (lit "v40")), Pvar (implode (lit "v39"))],
          Con (some («namespace».Short (implode (lit "None")))) [])])

/- HOL4: from_cakeProg_env_29 = write «source_to_flat_dest_call» source_to_flat_dest_call_v from_cakeProg_env_28 -/
def from_cakeProg_env_29 : sem_env v :=
  write (implode (lit "source_to_flat_dest_call")) source_to_flat_dest_call_v from_cakeProg_env_28

/- HOL4: source_to_flat_inline_app_v =
  Closure (merge_env from_cakeProg_env_29 (merge_env from_flatProg_env_54 init_env)) «v14»
    (Fun «v13»
       (Fun «v15»
          (Mat (Var (Short «v15»))
             [(Pcon (SOME (Short «[]»)) [],
               Con (SOME (Long «explorerProg» (Short «App»)))
                 [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                  Con (SOME (Long «explorerProg» (Short «Src»))) [Con (SOME (Long «Ast» (Short «Opapp»))) []];
                  Var (Short «v15»)]);
              (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
               Mat (Var (Short «v11»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con (SOME (Long «explorerProg» (Short «App»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                      Con (SOME (Long «explorerProg» (Short «Src»))) [Con (SOME (Long «Ast» (Short «Opapp»))) []];
                      Var (Short «v15»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «v10»; Pvar «v9»],
                   Mat (Var (Short «v9»))
                     [(Pcon (SOME (Short «[]»)) [],
                       If (App (Test Equal IntT) [Var (Short «v13»); Lit (IntLit 1)])
                         (Con (SOME (Long «explorerProg» (Short «App»)))
                            [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                             App Opapp [Var (Short «source_to_flat_astop_to_flatop»); Var (Short «v14»)];
                             Con (SOME (Short «::»))
                               [App Opapp
                                  [App Opapp [Var (Short «source_to_flat_tick_n»); Lit (IntLit 1)]; Var (Short «v10»)];
                                Con (SOME (Short «[]»)) []]])
                         (Mat (App Opapp [Var (Short «source_to_flat_dest_call»); Var (Short «v12»)])
                            [(Pcon (SOME (Short «None»)) [],
                              Con (SOME (Long «explorerProg» (Short «App»)))
                                [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                 Con (SOME (Long «explorerProg» (Short «Src»)))
                                   [Con (SOME (Long «Ast» (Short «Opapp»))) []]; Var (Short «v15»)]);
                             (Pcon (SOME (Short «Some»)) [Pvar «v6»],
                              Mat (Var (Short «v6»))
                                [(Pcon NONE [Pvar «v5»; Pvar «v4»],
                                  If (App (Test Equal IntT) [Var (Short «v13»); Lit (IntLit 2)])
                                    (Con (SOME (Long «explorerProg» (Short «App»)))
                                       [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                        App Opapp [Var (Short «source_to_flat_astop_to_flatop»); Var (Short «v14»)];
                                        Con (SOME (Short «::»))
                                          [App Opapp
                                             [App Opapp [Var (Short «source_to_flat_tick_n»); Lit (IntLit 2)];
                                              Var (Short «v4»)];
                                           Con (SOME (Short «::»)) [Var (Short «v10»); Con (SOME (Short «[]»)) []]]])
                                    (Mat (App Opapp [Var (Short «source_to_flat_dest_call»); Var (Short «v5»)])
                                       [(Pcon (SOME (Short «None»)) [],
                                         Con (SOME (Long «explorerProg» (Short «App»)))
                                           [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                            Con (SOME (Long «explorerProg» (Short «Src»)))
                                              [Con (SOME (Long «Ast» (Short «Opapp»))) []]; Var (Short «v15»)]);
                                        (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                                         Mat (Var (Short «v3»))
                                           [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                             Con (SOME (Long «explorerProg» (Short «App»)))
                                               [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                                                App Opapp
                                                  [Var (Short «source_to_flat_astop_to_flatop»); Var (Short «v14»)];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [App Opapp [Var (Short «source_to_flat_tick_n»); Lit (IntLit 3)];
                                                      Var (Short «v1»)];
                                                   Con (SOME (Short «::»))
                                                     [Var (Short «v4»);
                                                      Con (SOME (Short «::»))
                                                        [Var (Short «v10»); Con (SOME (Short «[]»)) []]]]])])]))])]));
                      (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
                       Con (SOME (Long «explorerProg» (Short «App»)))
                         [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                          Con (SOME (Long «explorerProg» (Short «Src»))) [Con (SOME (Long «Ast» (Short «Opapp»))) []];
                          Var (Short «v15»)])])])]))) -/
def source_to_flat_inline_app_v : v :=
  Closure (merge_env from_cakeProg_env_29 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v14"))
    (Fun (implode (lit "v13"))
      (Fun (implode (lit "v15"))
        (Mat (Ident («namespace».Short (implode (lit "v15"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                        []],
                  Ident («namespace».Short (implode (lit "v15")))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Mat (Ident («namespace».Short (implode (lit "v11"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp")))))
                              []],
                        Ident («namespace».Short (implode (lit "v15")))]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          ast.If
                            (App (Test ast.Equal IntT)
                              [Ident («namespace».Short (implode (lit "v13"))), ast.Lit (IntLit (int_of_num 1))])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "App")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_astop_to_flatop"))),
                                    Ident («namespace».Short (implode (lit "v14")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_tick_n"))),
                                            ast.Lit (IntLit (int_of_num 1))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (Mat
                              (App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_dest_call"))),
                                  Ident («namespace».Short (implode (lit "v12")))])
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Src")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Opapp")))))
                                            []],
                                      Ident («namespace».Short (implode (lit "v15")))]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v6"))],
                                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                                    [(Pcon none [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                                        ast.If
                                          (App (Test ast.Equal IntT)
                                            [Ident («namespace».Short (implode (lit "v13"))),
                                              ast.Lit (IntLit (int_of_num 2))])
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "source_to_flat_astop_to_flatop"))),
                                                  Ident («namespace».Short (implode (lit "v14")))],
                                              Con (some («namespace».Short (implode (lit "::"))))
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short (implode (lit "source_to_flat_tick_n"))),
                                                          ast.Lit (IntLit (int_of_num 2))],
                                                      Ident («namespace».Short (implode (lit "v4")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v10"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]])
                                          (Mat
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_dest_call"))),
                                                Ident («namespace».Short (implode (lit "v5")))])
                                            [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Src")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "Ast"))
                                                              («namespace».Short (implode (lit "Opapp")))))
                                                          []],
                                                    Ident («namespace».Short (implode (lit "v15")))]),
                                              (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                  [Pvar (implode (lit "v3"))],
                                                Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                  [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "App")))))
                                                        [Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "None_1")))))
                                                            [],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_to_flat_astop_to_flatop"))),
                                                              Ident («namespace».Short (implode (lit "v14")))],
                                                          Con (some («namespace».Short (implode (lit "::"))))
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "source_to_flat_tick_n"))),
                                                                      ast.Lit (IntLit (int_of_num 3))],
                                                                  Ident («namespace».Short (implode (lit "v1")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v4"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v10"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]])])]))])])),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Src")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Opapp")))))
                                    []],
                              Ident («namespace».Short (implode (lit "v15")))])])])])))

/- HOL4: from_cakeProg_env_30 = write «source_to_flat_inline_app» source_to_flat_inline_app_v from_cakeProg_env_29 -/
def from_cakeProg_env_30 : sem_env v :=
  write (implode (lit "source_to_flat_inline_app")) source_to_flat_inline_app_v from_cakeProg_env_29

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def flatlang_bool_id_v : v := (HOL.Aux.specPick fun x => NUM bool_id x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_30 (merge_env from_flatProg_env_54 init_env))
          (ast.Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (ast.Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: from_cakeProg_env_31 = write «flatlang_bool_id» flatlang_bool_id_v from_cakeProg_env_30 -/
def from_cakeProg_env_31 : sem_env v :=
  write (implode (lit "flatlang_bool_id")) flatlang_bool_id_v from_cakeProg_env_30

/- HOL4: flatlang_bool_v =
  Closure (merge_env from_cakeProg_env_31 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «explorerProg» (Short «Con»)))
          [Var (Short «v2»);
           Con (SOME (Short «Some»))
             [Con NONE
                [App Opapp [Var (Long «from_bvlProg» (Short «backend_common_bool_to_tag»)); Var (Short «v1»)];
                 Con (SOME (Short «Some»)) [Var (Short «flatlang_bool_id»)]]]; Con (SOME (Short «[]»)) []])) -/
def flatlang_bool_v : v :=
  Closure (merge_env from_cakeProg_env_31 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
        [Ident («namespace».Short (implode (lit "v2"))),
          Con (some («namespace».Short (implode (lit "Some"))))
            [Con none
                [App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_bvlProg"))
                          («namespace».Short (implode (lit "backend_common_bool_to_tag")))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Ident («namespace».Short (implode (lit "flatlang_bool_id")))]]],
          Con (some («namespace».Short (implode (lit "[]")))) []]))

/- HOL4: from_cakeProg_env_32 = write «flatlang_bool» flatlang_bool_v from_cakeProg_env_31 -/
def from_cakeProg_env_32 : sem_env v :=
  write (implode (lit "flatlang_bool")) flatlang_bool_v from_cakeProg_env_31

/- HOL4: namespace_nsbindlist_v =
  Closure (merge_env from_cakeProg_env_32 (merge_env from_flatProg_env_54 init_env)) «v6»
    (Fun «v5»
       (App Opapp
          [App Opapp
             [App Opapp
                [Var (Long «List» (Short «foldr»));
                 Fun «v4»
                   (Mat (Var (Short «v4»))
                      [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                        Fun «v1»
                          (App Opapp
                             [App Opapp [App Opapp [Var (Short «namespace_nsbind»); Var (Short «v3»)]; Var (Short «v2»)];
                              Var (Short «v1»)]))])]; Var (Short «v5»)]; Var (Short «v6»)])) -/
def namespace_nsbindlist_v : v :=
  Closure (merge_env from_cakeProg_env_32 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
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
                                      [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                        Ident («namespace».Short (implode (lit "v3")))],
                                    Ident («namespace».Short (implode (lit "v2")))],
                                Ident («namespace».Short (implode (lit "v1")))]))])],
              Ident («namespace».Short (implode (lit "v5")))],
          Ident («namespace».Short (implode (lit "v6")))]))

/- HOL4: from_cakeProg_env_33 = write «namespace_nsbindlist» namespace_nsbindlist_v from_cakeProg_env_32 -/
def from_cakeProg_env_33 : sem_env v :=
  write (implode (lit "namespace_nsbindlist")) namespace_nsbindlist_v from_cakeProg_env_32

/- HOL4: namespace_nslookupmod_v =
  Recclosure (merge_env from_cakeProg_env_33 (merge_env from_flatProg_env_54 init_env))
    [(«namespace_nslookupmod»,«v6»,
      Fun «v7»
        (Mat (Var (Short «v7»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Some»)) [Var (Short «v6»)]);
            (Pcon (SOME (Short «::»)) [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v6»))
               [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v3»; Pvar «v2»],
                 Mat (App Opapp [App Opapp [Var (Long «Alist» (Short «lookup»)); Var (Short «v2»)]; Var (Short «v5»)])
                   [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                    (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                     App Opapp [App Opapp [Var (Short «namespace_nslookupmod»); Var (Short «v1»)]; Var (Short «v4»)])])])]))]
    «namespace_nslookupmod» -/
def namespace_nslookupmod_v : v :=
  Recclosure (merge_env from_cakeProg_env_33 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "namespace_nslookupmod"), implode (lit "v6"),
        Fun (implode (lit "v7"))
          (Mat (Ident («namespace».Short (implode (lit "v7"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "Some")))) [Ident («namespace».Short (implode (lit "v6")))]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v6"))))
                  [(Pcon
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Bind_1")))))
                        [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "Alist"))
                                    («namespace».Short (implode (lit "lookup")))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v5")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Con (some («namespace».Short (implode (lit "None")))) []),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "namespace_nslookupmod"))),
                                    Ident («namespace».Short (implode (lit "v1")))],
                                Ident («namespace».Short (implode (lit "v4")))])])])]))]
    (implode (lit "namespace_nslookupmod"))

/- HOL4: from_cakeProg_env_34 = write «namespace_nslookupmod» namespace_nslookupmod_v from_cakeProg_env_33 -/
def from_cakeProg_env_34 : sem_env v :=
  write (implode (lit "namespace_nslookupmod")) namespace_nslookupmod_v from_cakeProg_env_33

/- HOL4: namespace_nsopen_v =
  Closure (merge_env from_cakeProg_env_34 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v2»)]) (Con (SOME (Short «None»)) [])
          (App Opapp [App Opapp [Var (Short «namespace_nslookupmod»); Var (Short «v1»)]; Var (Short «v2»)]))) -/
def namespace_nsopen_v : v :=
  Closure (merge_env from_cakeProg_env_34 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (ast.If
        (App Opapp
          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
            Ident («namespace».Short (implode (lit "v2")))])
        (Con (some («namespace».Short (implode (lit "None")))) [])
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "namespace_nslookupmod"))),
                Ident («namespace».Short (implode (lit "v1")))],
            Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_cakeProg_env_35 = write «namespace_nsopen» namespace_nsopen_v from_cakeProg_env_34 -/
def from_cakeProg_env_35 : sem_env v :=
  write (implode (lit "namespace_nsopen")) namespace_nsopen_v from_cakeProg_env_34

/- HOL4: source_to_flat_open_compile_env_v =
  Closure (merge_env from_cakeProg_env_35 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v3»
       (Mat
          (App Opapp
             [App Opapp [Var (Short «namespace_nsopen»); Var (Short «v4»)];
              App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefv»)); Var (Short «v3»)]])
          [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «namespace_nsopen»); Var (Short «v4»)];
                  App Opapp
                    [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefc»)); Var (Short «v3»)]])
              [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                Con (SOME (Short «Some»))
                  [Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment»))) [Var (Short «v1»); Var (Short «v2»)]])])])) -/
def source_to_flat_open_compile_env_v : v :=
  Closure (merge_env from_cakeProg_env_35 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "namespace_nsopen"))),
                Ident («namespace».Short (implode (lit "v4")))],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                Ident («namespace».Short (implode (lit "v3")))]])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Con (some («namespace».Short (implode (lit "None")))) []),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "namespace_nsopen"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                      Ident («namespace».Short (implode (lit "v3")))]])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Con (some («namespace».Short (implode (lit "None")))) []),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "Some"))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Recordtypeenvironment")))))
                        [Ident («namespace».Short (implode (lit "v1"))),
                          Ident («namespace».Short (implode (lit "v2")))]])])]))

/- HOL4: from_cakeProg_env_36 =
  write «source_to_flat_open_compile_env» source_to_flat_open_compile_env_v from_cakeProg_env_35 -/
def from_cakeProg_env_36 : sem_env v :=
  write (implode (lit "source_to_flat_open_compile_env")) source_to_flat_open_compile_env_v from_cakeProg_env_35

/- HOL4: namespace_nsappend_v =
  Closure (merge_env from_cakeProg_env_36 (merge_env from_flatProg_env_54 init_env)) «v6»
    (Fun «v5»
       (Mat (Var (Short «v6»))
          [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v4»; Pvar «v3»],
            Mat (Var (Short «v5»))
              [(Pcon (SOME (Long «from_labProg» (Short «Bind_1»))) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Long «from_labProg» (Short «Bind_1»)))
                  [App ListAppend [Var (Short «v4»); Var (Short «v2»)];
                   App ListAppend [Var (Short «v3»); Var (Short «v1»)]])])])) -/
def namespace_nsappend_v : v :=
  Closure (merge_env from_cakeProg_env_36 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Mat (Ident («namespace».Short (implode (lit "v6"))))
        [(Pcon (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
              [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
            Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
                    [App ListAppend
                        [Ident («namespace».Short (implode (lit "v4"))),
                          Ident («namespace».Short (implode (lit "v2")))],
                      App ListAppend
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v1")))]])])]))

/- HOL4: from_cakeProg_env_37 = write «namespace_nsappend» namespace_nsappend_v from_cakeProg_env_36 -/
def from_cakeProg_env_37 : sem_env v :=
  write (implode (lit "namespace_nsappend")) namespace_nsappend_v from_cakeProg_env_36

/- HOL4: source_to_flat_extend_env_v =
  Closure (merge_env from_cakeProg_env_37 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment»)))
          [App Opapp
             [App Opapp
                [Var (Short «namespace_nsappend»);
                 App Opapp
                   [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefc»)); Var (Short «v1»)]];
              App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefc»)); Var (Short «v2»)]];
           App Opapp
             [App Opapp
                [Var (Short «namespace_nsappend»);
                 App Opapp
                   [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefv»)); Var (Short «v1»)]];
              App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefv»)); Var (Short «v2»)]]])) -/
def source_to_flat_extend_env_v : v :=
  Closure (merge_env from_cakeProg_env_37 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con
        (some
          («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Recordtypeenvironment")))))
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "namespace_nsappend"))),
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                      Ident («namespace».Short (implode (lit "v1")))]],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                  Ident («namespace».Short (implode (lit "v2")))]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "namespace_nsappend"))),
                  App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_labProg"))
                          («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                      Ident («namespace».Short (implode (lit "v1")))]],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                  Ident («namespace».Short (implode (lit "v2")))]]]))

/- HOL4: from_cakeProg_env_38 = write «source_to_flat_extend_env» source_to_flat_extend_env_v from_cakeProg_env_37 -/
def from_cakeProg_env_38 : sem_env v :=
  write (implode (lit "source_to_flat_extend_env")) source_to_flat_extend_env_v from_cakeProg_env_37

/- HOL4: source_to_flat_pat_tups_v =
  Recclosure (merge_env from_cakeProg_env_38 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_pat_tups»,«v5»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
             Let (SOME «v1»)
               (App Opapp
                  [App Opapp [Var (Long «from_closProg» (Short «backend_common_mk_cons»)); Var (Short «v5»)];
                   App (Arith Add IntT)
                     [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]; Lit (IntLit 1)]])
               (Con (SOME (Short «::»))
                  [Con NONE
                     [Var (Short «v3»);
                      Con (SOME (Long «from_labProg» (Short «Local»))) [Var (Short «v1»); Var (Short «v3»)]];
                   App Opapp [App Opapp [Var (Short «source_to_flat_pat_tups»); Var (Short «v5»)]; Var (Short «v2»)]]))]))]
    «source_to_flat_pat_tups» -/
def source_to_flat_pat_tups_v : v :=
  Recclosure (merge_env from_cakeProg_env_38 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_pat_tups"), implode (lit "v5"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_closProg"))
                              («namespace».Short (implode (lit "backend_common_mk_cons")))),
                          Ident («namespace».Short (implode (lit "v5")))],
                      App (Arith ast.Add IntT)
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "length")))),
                              Ident («namespace».Short (implode (lit "v2")))],
                          ast.Lit (IntLit (int_of_num 1))]])
                  (Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Local")))))
                            [Ident («namespace».Short (implode (lit "v1"))),
                              Ident («namespace».Short (implode (lit "v3")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_pat_tups"))),
                              Ident («namespace».Short (implode (lit "v5")))],
                          Ident («namespace».Short (implode (lit "v2")))]]))]))]
    (implode (lit "source_to_flat_pat_tups"))

/- HOL4: from_cakeProg_env_39 = write «source_to_flat_pat_tups» source_to_flat_pat_tups_v from_cakeProg_env_38 -/
def from_cakeProg_env_39 : sem_env v :=
  write (implode (lit "source_to_flat_pat_tups")) source_to_flat_pat_tups_v from_cakeProg_env_38

/- HOL4: source_to_flat_compile_pat_v =
  Recclosure (merge_env from_cakeProg_env_39 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_compile_pat»,«v11»,
      Fun «v12»
        (Mat (Var (Short «v12»))
           [(Pcon (SOME (Long «Ast» (Short «Pany»))) [],Con (SOME (Long «explorerProg» (Short «Pany»))) []);
            (Pcon (SOME (Long «Ast» (Short «Pvar»))) [Pvar «v1»],
             Con (SOME (Long «explorerProg» (Short «Pvar»))) [Var (Short «v1»)]);
            (Pcon (SOME (Long «Ast» (Short «Plit»))) [Pvar «v2»],
             Con (SOME (Long «explorerProg» (Short «Plit»))) [Var (Short «v2»)]);
            (Pcon (SOME (Long «Ast» (Short «Pcon»))) [Pvar «v5»; Pvar «v4»],
             Con (SOME (Long «explorerProg» (Short «Pcon»)))
               [App Opapp
                  [Var (Long «Option» (Short «join»));
                   App Opapp
                     [App Opapp
                        [Var (Long «Option» (Short «map»));
                         App Opapp
                           [Var (Short «namespace_nslookup»);
                            App Opapp
                              [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefc»));
                               Var (Short «v11»)]]]; Var (Short «v5»)]];
                App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v3»
                        (App Opapp
                           [App Opapp [Var (Short «source_to_flat_compile_pat»); Var (Short «v11»)]; Var (Short «v3»)])];
                   Var (Short «v4»)]]);
            (Pcon (SOME (Long «Ast» (Short «Pref»))) [Pvar «v6»],
             Con (SOME (Long «explorerProg» (Short «Pref»)))
               [App Opapp [App Opapp [Var (Short «source_to_flat_compile_pat»); Var (Short «v11»)]; Var (Short «v6»)]]);
            (Pcon (SOME (Long «Ast» (Short «Pas»))) [Pvar «v8»; Pvar «v7»],
             Con (SOME (Long «explorerProg» (Short «Pas»)))
               [App Opapp [App Opapp [Var (Short «source_to_flat_compile_pat»); Var (Short «v11»)]; Var (Short «v8»)];
                Var (Short «v7»)]);
            (Pcon (SOME (Long «Ast» (Short «Ptannot»))) [Pvar «v10»; Pvar «v9»],
             App Opapp [App Opapp [Var (Short «source_to_flat_compile_pat»); Var (Short «v11»)]; Var (Short «v10»)])]))]
    «source_to_flat_compile_pat» -/
def source_to_flat_compile_pat_v : v :=
  Recclosure (merge_env from_cakeProg_env_39 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_compile_pat"), implode (lit "v11"),
        Fun (implode (lit "v12"))
          (Mat (Ident («namespace».Short (implode (lit "v12"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pany"))))) [],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pany")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pvar")))))
                  [Pvar (implode (lit "v1"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pvar")))))
                  [Ident («namespace».Short (implode (lit "v1")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Plit")))))
                  [Pvar (implode (lit "v2"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Plit")))))
                  [Ident («namespace».Short (implode (lit "v2")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pcon")))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pcon")))))
                  [App Opapp
                      [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "join")))),
                        App Opapp
                          [App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "map")))),
                                App Opapp
                                  [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                                    App Opapp
                                      [Ident
                                          («namespace».Long (implode (lit "from_labProg"))
                                            («namespace».Short
                                              (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                                        Ident («namespace».Short (implode (lit "v11")))]]],
                            Ident («namespace».Short (implode (lit "v5")))]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Fun (implode (lit "v3"))
                              (App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v3")))])],
                        Ident («namespace».Short (implode (lit "v4")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pref")))))
                  [Pvar (implode (lit "v6"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pref")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v6")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Pas")))))
                  [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pas")))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                            Ident («namespace».Short (implode (lit "v11")))],
                        Ident («namespace».Short (implode (lit "v8")))],
                    Ident («namespace».Short (implode (lit "v7")))]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptannot")))))
                  [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                        Ident («namespace».Short (implode (lit "v11")))],
                    Ident («namespace».Short (implode (lit "v10")))])]))]
    (implode (lit "source_to_flat_compile_pat"))

/- HOL4: from_cakeProg_env_40 = write «source_to_flat_compile_pat» source_to_flat_compile_pat_v from_cakeProg_env_39 -/
def from_cakeProg_env_40 : sem_env v :=
  write (implode (lit "source_to_flat_compile_pat")) source_to_flat_compile_pat_v from_cakeProg_env_39

/- HOL4: <pretty text omitted: 112873 term nodes> -/
def source_to_flat_compile_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_40 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_compile_exp"), implode (lit "v58"),
        Fun (implode (lit "v59"))
          (Fun (implode (lit "v60"))
            (Mat (Ident («namespace».Short (implode (lit "v60"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Ident («namespace».Short (implode (lit "v4")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "join")))),
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Option"))
                                      («namespace».Short (implode (lit "map")))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "o"))),
                                          Ident
                                            («namespace».Short (implode (lit "source_to_flat_type_group_id_type")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                                              Ident («namespace».Short (implode (lit "v59")))]]]],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v5")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v16"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                Ident («namespace».Short (implode (lit "v59")))]],
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Glob")))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Mat (Ident («namespace».Short (implode (lit "v10"))))
                                [(Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Noinfo")))))
                                      [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Noinfo")))))
                                              []]]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infolit")))))
                                      [Pvar (implode (lit "v7"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Ident («namespace».Short (implode (lit "v7")))]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infoprim")))))
                                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Infoprim")))))
                                              [Ident («namespace».Short (implode (lit "v9"))),
                                                Ident («namespace».Short (implode (lit "v8")))]]])]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Local")))))
                                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Local")))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                          Ident («namespace».Short (implode (lit "v58")))],
                      Ident («namespace».Short (implode (lit "v18"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "Local")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v18")))]],
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                  Ident («namespace».Short (implode (lit "v59")))]]]],
                                  Ident («namespace».Short (implode (lit "v59")))]],
                          Ident («namespace».Short (implode (lit "v17")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_to_flat_dest_inline"))),
                                Ident («namespace».Short (implode (lit "v59")))],
                            Ident («namespace».Short (implode (lit "v31")))],
                        Ident («namespace».Short (implode (lit "v30")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v31"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Aallocempty")))))
                                []])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "foldr")))),
                                      Fun (implode (lit "v20"))
                                        (Fun (implode (lit "v19"))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Let")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Ident («namespace».Short (implode (lit "v20"))),
                                              Ident («namespace».Short (implode (lit "v19")))]))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Src")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Aalloc")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Lit")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Intlit")))))
                                                [ast.Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Lit")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Intlit")))))
                                                    [ast.Lit (IntLit (int_of_num 0))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]]])
                          (ast.If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v31"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval")))))
                                  []])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Mat")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Con")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                Ident («namespace».Short (implode (lit "v58")))],
                                            Ident («namespace».Short (implode (lit "v59")))],
                                        Ident («namespace».Short (implode (lit "v30")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Pcon")))))
                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Pany")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Pany")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Pany")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Pany")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Pvar")))))
                                                                  [ast.Lit (StrLit (implode (lit "bytes")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Pvar")))))
                                                                      [ast.Lit (StrLit (implode (lit "words")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Src")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Eval")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_local")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        ast.Lit (StrLit (implode (lit "bytes")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "words")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [ast.Lit (StrLit (implode (lit "r")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Globalvarlookup")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "El")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "r")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (ast.If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v31"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Env_id")))))
                                    []])
                              (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "El")))))
                                          [ast.Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v58")))],
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Ident («namespace».Short (implode (lit "v30")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                    Mat (Ident («namespace».Short (implode (lit "v25"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_to_flat_compile_exps"))),
                                                        Ident («namespace».Short (implode (lit "v58")))],
                                                    Ident («namespace».Short (implode (lit "v59")))],
                                                Ident («namespace».Short (implode (lit "v30")))])
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_local")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    ast.Lit (StrLit (implode []))]),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                Ident («namespace».Short (implode (lit "v22"))))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "El")))))
                                                [ast.Lit (IntLit (int_of_num 0))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_to_flat_compile_exps"))),
                                                          Ident («namespace».Short (implode (lit "v58")))],
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Ident («namespace».Short (implode (lit "v30")))]])])])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_astop_to_flatop"))),
                                      Ident («namespace».Short (implode (lit "v31")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v29"))],
                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                          [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_to_flat_inline_app"))),
                                          Ident («namespace».Short (implode (lit "v28")))],
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  Mat (Ident («namespace».Short (implode (lit "v34"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Andalso")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Lt) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Orelse")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Leq) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v37")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v36")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v35")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v38")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v43")), Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                  Mat (Ident («namespace».Short (implode (lit "v43"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v41")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v40"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v40")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Ident («namespace».Short (implode (lit "v58")))]],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                            Ident («namespace».Short (implode (lit "v40")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "Local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Ident («namespace».Short (implode (lit "v40")))]],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                        Ident («namespace».Short (implode (lit "v59")))]]]],
                                        Ident («namespace».Short (implode (lit "v59")))]],
                                Ident («namespace».Short (implode (lit "v41")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                  Let (some (implode (lit "v46")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "fst")))],
                        Ident («namespace».Short (implode (lit "v48")))])
                    (Let (some (implode (lit "v44")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "namespace_nsbindlist"))),
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v45"))
                                        (Con none
                                          [Ident («namespace».Short (implode (lit "v45"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Local")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v45")))]])],
                                  Ident («namespace».Short (implode (lit "v46")))]],
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                              Ident («namespace».Short (implode (lit "v59")))]])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v48")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v47")))]]))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v50")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v52")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_to_flat_open_compile_env"))),
                            Ident («namespace».Short (implode (lit "v55")))],
                        Ident («namespace».Short (implode (lit "v59")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v53"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                    Ident («namespace».Short (implode (lit "v58")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_extend_env"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v59")))]],
                            Ident («namespace».Short (implode (lit "v54")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v57")))])]))),
      (implode (lit "source_to_flat_compile_exps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "source_to_flat_compile_pes"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Let (some (implode (lit "v2")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                              Ident («namespace».Short (implode (lit "v4")))])
                          (Let (some (implode (lit "v1")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_pat_tups"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                Ident («namespace».Short (implode (lit "v2")))])
                            (Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "const"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "namespace_nsbindlist"))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                Ident («namespace».Short (implode (lit "v8")))]]]],
                                                Ident («namespace».Short (implode (lit "v8")))]],
                                        Ident («namespace».Short (implode (lit "v3")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v5")))]])))])]))),
      (implode (lit "source_to_flat_compile_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_to_flat_compile_exp"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "namespace_nsbind"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Local")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))]],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v8")))]]]],
                                                      Ident («namespace».Short (implode (lit "v8")))]],
                                              Ident («namespace».Short (implode (lit "v1")))]]],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v5")))]])])])])))]
    (implode (lit "source_to_flat_compile_exp"))

/- HOL4: <pretty text omitted: 112893 term nodes> -/
def source_to_flat_compile_exps_v : v :=
  Recclosure (merge_env from_cakeProg_env_40 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_compile_exp"), implode (lit "v58"),
        Fun (implode (lit "v59"))
          (Fun (implode (lit "v60"))
            (Mat (Ident («namespace».Short (implode (lit "v60"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Ident («namespace».Short (implode (lit "v4")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "join")))),
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Option"))
                                      («namespace».Short (implode (lit "map")))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "o"))),
                                          Ident
                                            («namespace».Short (implode (lit "source_to_flat_type_group_id_type")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                                              Ident («namespace».Short (implode (lit "v59")))]]]],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v5")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v16"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                Ident («namespace».Short (implode (lit "v59")))]],
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Glob")))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Mat (Ident («namespace».Short (implode (lit "v10"))))
                                [(Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Noinfo")))))
                                      [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Noinfo")))))
                                              []]]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infolit")))))
                                      [Pvar (implode (lit "v7"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Ident («namespace».Short (implode (lit "v7")))]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infoprim")))))
                                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Infoprim")))))
                                              [Ident («namespace».Short (implode (lit "v9"))),
                                                Ident («namespace».Short (implode (lit "v8")))]]])]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Local")))))
                                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Local")))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                          Ident («namespace».Short (implode (lit "v58")))],
                      Ident («namespace».Short (implode (lit "v18"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "Local")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v18")))]],
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                  Ident («namespace».Short (implode (lit "v59")))]]]],
                                  Ident («namespace».Short (implode (lit "v59")))]],
                          Ident («namespace».Short (implode (lit "v17")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_to_flat_dest_inline"))),
                                Ident («namespace».Short (implode (lit "v59")))],
                            Ident («namespace».Short (implode (lit "v31")))],
                        Ident («namespace».Short (implode (lit "v30")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v31"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Aallocempty")))))
                                []])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "foldr")))),
                                      Fun (implode (lit "v20"))
                                        (Fun (implode (lit "v19"))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Let")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Ident («namespace».Short (implode (lit "v20"))),
                                              Ident («namespace».Short (implode (lit "v19")))]))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Src")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Aalloc")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Lit")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Intlit")))))
                                                [ast.Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Lit")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Intlit")))))
                                                    [ast.Lit (IntLit (int_of_num 0))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]]])
                          (ast.If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v31"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval")))))
                                  []])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Mat")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Con")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                Ident («namespace».Short (implode (lit "v58")))],
                                            Ident («namespace».Short (implode (lit "v59")))],
                                        Ident («namespace».Short (implode (lit "v30")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Pcon")))))
                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Pany")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Pany")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Pany")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Pany")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Pvar")))))
                                                                  [ast.Lit (StrLit (implode (lit "bytes")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Pvar")))))
                                                                      [ast.Lit (StrLit (implode (lit "words")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Src")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Eval")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_local")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        ast.Lit (StrLit (implode (lit "bytes")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "words")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [ast.Lit (StrLit (implode (lit "r")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Globalvarlookup")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "El")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "r")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (ast.If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v31"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Env_id")))))
                                    []])
                              (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "El")))))
                                          [ast.Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v58")))],
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Ident («namespace».Short (implode (lit "v30")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                    Mat (Ident («namespace».Short (implode (lit "v25"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_to_flat_compile_exps"))),
                                                        Ident («namespace».Short (implode (lit "v58")))],
                                                    Ident («namespace».Short (implode (lit "v59")))],
                                                Ident («namespace».Short (implode (lit "v30")))])
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_local")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    ast.Lit (StrLit (implode []))]),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                Ident («namespace».Short (implode (lit "v22"))))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "El")))))
                                                [ast.Lit (IntLit (int_of_num 0))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_to_flat_compile_exps"))),
                                                          Ident («namespace».Short (implode (lit "v58")))],
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Ident («namespace».Short (implode (lit "v30")))]])])])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_astop_to_flatop"))),
                                      Ident («namespace».Short (implode (lit "v31")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v29"))],
                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                          [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_to_flat_inline_app"))),
                                          Ident («namespace».Short (implode (lit "v28")))],
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  Mat (Ident («namespace».Short (implode (lit "v34"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Andalso")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Lt) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Orelse")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Leq) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v37")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v36")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v35")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v38")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v43")), Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                  Mat (Ident («namespace».Short (implode (lit "v43"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v41")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v40"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v40")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Ident («namespace».Short (implode (lit "v58")))]],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                            Ident («namespace».Short (implode (lit "v40")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "Local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Ident («namespace».Short (implode (lit "v40")))]],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                        Ident («namespace».Short (implode (lit "v59")))]]]],
                                        Ident («namespace».Short (implode (lit "v59")))]],
                                Ident («namespace».Short (implode (lit "v41")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                  Let (some (implode (lit "v46")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "fst")))],
                        Ident («namespace».Short (implode (lit "v48")))])
                    (Let (some (implode (lit "v44")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "namespace_nsbindlist"))),
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v45"))
                                        (Con none
                                          [Ident («namespace».Short (implode (lit "v45"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Local")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v45")))]])],
                                  Ident («namespace».Short (implode (lit "v46")))]],
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                              Ident («namespace».Short (implode (lit "v59")))]])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v48")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v47")))]]))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v50")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v52")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_to_flat_open_compile_env"))),
                            Ident («namespace».Short (implode (lit "v55")))],
                        Ident («namespace».Short (implode (lit "v59")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v53"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                    Ident («namespace».Short (implode (lit "v58")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_extend_env"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v59")))]],
                            Ident («namespace».Short (implode (lit "v54")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v57")))])]))),
      (implode (lit "source_to_flat_compile_exps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "source_to_flat_compile_pes"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Let (some (implode (lit "v2")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                              Ident («namespace».Short (implode (lit "v4")))])
                          (Let (some (implode (lit "v1")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_pat_tups"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                Ident («namespace».Short (implode (lit "v2")))])
                            (Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "const"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "namespace_nsbindlist"))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                Ident («namespace».Short (implode (lit "v8")))]]]],
                                                Ident («namespace».Short (implode (lit "v8")))]],
                                        Ident («namespace».Short (implode (lit "v3")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v5")))]])))])]))),
      (implode (lit "source_to_flat_compile_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_to_flat_compile_exp"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "namespace_nsbind"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Local")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))]],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v8")))]]]],
                                                      Ident («namespace».Short (implode (lit "v8")))]],
                                              Ident («namespace».Short (implode (lit "v1")))]]],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v5")))]])])])])))]
    (implode (lit "source_to_flat_compile_exps"))

/- HOL4: <pretty text omitted: 112893 term nodes> -/
def source_to_flat_compile_funs_v : v :=
  Recclosure (merge_env from_cakeProg_env_40 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_compile_exp"), implode (lit "v58"),
        Fun (implode (lit "v59"))
          (Fun (implode (lit "v60"))
            (Mat (Ident («namespace».Short (implode (lit "v60"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Ident («namespace».Short (implode (lit "v4")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "join")))),
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Option"))
                                      («namespace».Short (implode (lit "map")))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "o"))),
                                          Ident
                                            («namespace».Short (implode (lit "source_to_flat_type_group_id_type")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                                              Ident («namespace».Short (implode (lit "v59")))]]]],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v5")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v16"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                Ident («namespace».Short (implode (lit "v59")))]],
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Glob")))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Mat (Ident («namespace».Short (implode (lit "v10"))))
                                [(Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Noinfo")))))
                                      [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Noinfo")))))
                                              []]]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infolit")))))
                                      [Pvar (implode (lit "v7"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Ident («namespace».Short (implode (lit "v7")))]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infoprim")))))
                                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Infoprim")))))
                                              [Ident («namespace».Short (implode (lit "v9"))),
                                                Ident («namespace».Short (implode (lit "v8")))]]])]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Local")))))
                                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Local")))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                          Ident («namespace».Short (implode (lit "v58")))],
                      Ident («namespace».Short (implode (lit "v18"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "Local")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v18")))]],
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                  Ident («namespace».Short (implode (lit "v59")))]]]],
                                  Ident («namespace».Short (implode (lit "v59")))]],
                          Ident («namespace».Short (implode (lit "v17")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_to_flat_dest_inline"))),
                                Ident («namespace».Short (implode (lit "v59")))],
                            Ident («namespace».Short (implode (lit "v31")))],
                        Ident («namespace».Short (implode (lit "v30")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v31"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Aallocempty")))))
                                []])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "foldr")))),
                                      Fun (implode (lit "v20"))
                                        (Fun (implode (lit "v19"))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Let")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Ident («namespace».Short (implode (lit "v20"))),
                                              Ident («namespace».Short (implode (lit "v19")))]))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Src")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Aalloc")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Lit")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Intlit")))))
                                                [ast.Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Lit")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Intlit")))))
                                                    [ast.Lit (IntLit (int_of_num 0))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]]])
                          (ast.If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v31"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval")))))
                                  []])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Mat")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Con")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                Ident («namespace».Short (implode (lit "v58")))],
                                            Ident («namespace».Short (implode (lit "v59")))],
                                        Ident («namespace».Short (implode (lit "v30")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Pcon")))))
                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Pany")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Pany")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Pany")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Pany")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Pvar")))))
                                                                  [ast.Lit (StrLit (implode (lit "bytes")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Pvar")))))
                                                                      [ast.Lit (StrLit (implode (lit "words")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Src")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Eval")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_local")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        ast.Lit (StrLit (implode (lit "bytes")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "words")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [ast.Lit (StrLit (implode (lit "r")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Globalvarlookup")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "El")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "r")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (ast.If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v31"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Env_id")))))
                                    []])
                              (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "El")))))
                                          [ast.Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v58")))],
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Ident («namespace».Short (implode (lit "v30")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                    Mat (Ident («namespace».Short (implode (lit "v25"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_to_flat_compile_exps"))),
                                                        Ident («namespace».Short (implode (lit "v58")))],
                                                    Ident («namespace».Short (implode (lit "v59")))],
                                                Ident («namespace».Short (implode (lit "v30")))])
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_local")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    ast.Lit (StrLit (implode []))]),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                Ident («namespace».Short (implode (lit "v22"))))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "El")))))
                                                [ast.Lit (IntLit (int_of_num 0))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_to_flat_compile_exps"))),
                                                          Ident («namespace».Short (implode (lit "v58")))],
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Ident («namespace».Short (implode (lit "v30")))]])])])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_astop_to_flatop"))),
                                      Ident («namespace».Short (implode (lit "v31")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v29"))],
                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                          [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_to_flat_inline_app"))),
                                          Ident («namespace».Short (implode (lit "v28")))],
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  Mat (Ident («namespace».Short (implode (lit "v34"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Andalso")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Lt) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Orelse")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Leq) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v37")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v36")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v35")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v38")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v43")), Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                  Mat (Ident («namespace».Short (implode (lit "v43"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v41")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v40"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v40")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Ident («namespace».Short (implode (lit "v58")))]],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                            Ident («namespace».Short (implode (lit "v40")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "Local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Ident («namespace».Short (implode (lit "v40")))]],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                        Ident («namespace».Short (implode (lit "v59")))]]]],
                                        Ident («namespace».Short (implode (lit "v59")))]],
                                Ident («namespace».Short (implode (lit "v41")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                  Let (some (implode (lit "v46")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "fst")))],
                        Ident («namespace».Short (implode (lit "v48")))])
                    (Let (some (implode (lit "v44")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "namespace_nsbindlist"))),
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v45"))
                                        (Con none
                                          [Ident («namespace».Short (implode (lit "v45"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Local")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v45")))]])],
                                  Ident («namespace».Short (implode (lit "v46")))]],
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                              Ident («namespace».Short (implode (lit "v59")))]])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v48")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v47")))]]))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v50")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v52")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_to_flat_open_compile_env"))),
                            Ident («namespace».Short (implode (lit "v55")))],
                        Ident («namespace».Short (implode (lit "v59")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v53"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                    Ident («namespace».Short (implode (lit "v58")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_extend_env"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v59")))]],
                            Ident («namespace».Short (implode (lit "v54")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v57")))])]))),
      (implode (lit "source_to_flat_compile_exps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "source_to_flat_compile_pes"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Let (some (implode (lit "v2")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                              Ident («namespace».Short (implode (lit "v4")))])
                          (Let (some (implode (lit "v1")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_pat_tups"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                Ident («namespace».Short (implode (lit "v2")))])
                            (Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "const"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "namespace_nsbindlist"))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                Ident («namespace».Short (implode (lit "v8")))]]]],
                                                Ident («namespace».Short (implode (lit "v8")))]],
                                        Ident («namespace».Short (implode (lit "v3")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v5")))]])))])]))),
      (implode (lit "source_to_flat_compile_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_to_flat_compile_exp"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "namespace_nsbind"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Local")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))]],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v8")))]]]],
                                                      Ident («namespace».Short (implode (lit "v8")))]],
                                              Ident («namespace».Short (implode (lit "v1")))]]],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v5")))]])])])])))]
    (implode (lit "source_to_flat_compile_funs"))

/- HOL4: <pretty text omitted: 112873 term nodes> -/
def source_to_flat_compile_pes_v : v :=
  Recclosure (merge_env from_cakeProg_env_40 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_compile_exp"), implode (lit "v58"),
        Fun (implode (lit "v59"))
          (Fun (implode (lit "v60"))
            (Mat (Ident («namespace».Short (implode (lit "v60"))))
              [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                    [Pvar (implode (lit "v1"))],
                  Con
                    (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v1")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v3")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                    [Pvar (implode (lit "v4"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Ident («namespace».Short (implode (lit "v4")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "Option")) («namespace».Short (implode (lit "join")))),
                          App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "Option"))
                                      («namespace».Short (implode (lit "map")))),
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "o"))),
                                          Ident
                                            («namespace».Short (implode (lit "source_to_flat_type_group_id_type")))],
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short
                                                    (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                                              Ident («namespace».Short (implode (lit "v59")))]]]],
                              Ident («namespace».Short (implode (lit "v6")))]],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v5")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                    [Pvar (implode (lit "v16"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "namespace_nslookup"))),
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                Ident («namespace».Short (implode (lit "v59")))]],
                        Ident («namespace».Short (implode (lit "v16")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v15"))],
                        Mat (Ident («namespace».Short (implode (lit "v15"))))
                          [(Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Glob")))))
                                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                              Mat (Ident («namespace».Short (implode (lit "v10"))))
                                [(Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Noinfo")))))
                                      [],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Noinfo")))))
                                              []]]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infolit")))))
                                      [Pvar (implode (lit "v7"))],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "Lit")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Ident («namespace».Short (implode (lit "v7")))]),
                                  (Pcon
                                      (some
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short (implode (lit "Infoprim")))))
                                      [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              []],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Glob")))))
                                          [Ident («namespace».Short (implode (lit "v12"))),
                                            Ident («namespace».Short (implode (lit "v11"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Infoprim")))))
                                              [Ident («namespace».Short (implode (lit "v9"))),
                                                Ident («namespace».Short (implode (lit "v8")))]]])]),
                            (Pcon
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Local")))))
                                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                              App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_var"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        []],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Local")))))
                                    [Ident («namespace».Short (implode (lit "v14"))),
                                      Ident («namespace».Short (implode (lit "v13")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                    [Pvar (implode (lit "v18")), Pvar (implode (lit "v17"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                          Ident («namespace».Short (implode (lit "v58")))],
                      Ident («namespace».Short (implode (lit "v18"))),
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_labProg"))
                                          («namespace».Short
                                            (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                      App Opapp
                                        [Ident («namespace».Short (implode (lit "const"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                      Ident («namespace».Short (implode (lit "v18")))],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short (implode (lit "Local")))))
                                                    [Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "None_1")))))
                                                        [],
                                                      Ident («namespace».Short (implode (lit "v18")))]],
                                              App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "from_labProg"))
                                                      («namespace».Short
                                                        (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                  Ident («namespace».Short (implode (lit "v59")))]]]],
                                  Ident («namespace».Short (implode (lit "v59")))]],
                          Ident («namespace».Short (implode (lit "v17")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                    [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "source_to_flat_dest_inline"))),
                                Ident («namespace».Short (implode (lit "v59")))],
                            Ident («namespace».Short (implode (lit "v31")))],
                        Ident («namespace».Short (implode (lit "v30")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v31"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "Ast"))
                                    («namespace».Short (implode (lit "Aallocempty")))))
                                []])
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "foldr")))),
                                      Fun (implode (lit "v20"))
                                        (Fun (implode (lit "v19"))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Let")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con (some («namespace».Short (implode (lit "None")))) [],
                                              Ident («namespace».Short (implode (lit "v20"))),
                                              Ident («namespace».Short (implode (lit "v19")))]))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Src")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "Ast"))
                                                («namespace».Short (implode (lit "Aalloc")))))
                                            []],
                                      Con (some («namespace».Short (implode (lit "::"))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "Lit")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Intlit")))))
                                                [ast.Lit (IntLit (int_of_num 0))]],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Lit")))))
                                                [Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "None_1")))))
                                                    [],
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "Ast"))
                                                        («namespace».Short (implode (lit "Intlit")))))
                                                    [ast.Lit (IntLit (int_of_num 0))]],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]]])
                          (ast.If
                            (App Equality
                              [Ident («namespace».Short (implode (lit "v31"))),
                                Con
                                  (some
                                    («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval")))))
                                  []])
                            (Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Mat")))))
                              [Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "None_1")))))
                                  [],
                                Con
                                  (some
                                    («namespace».Long (implode (lit "explorerProg"))
                                      («namespace».Short (implode (lit "Con")))))
                                  [Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      [],
                                    Con (some («namespace».Short (implode (lit "None")))) [],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                Ident («namespace».Short (implode (lit "v58")))],
                                            Ident («namespace».Short (implode (lit "v59")))],
                                        Ident («namespace».Short (implode (lit "v30")))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Pcon")))))
                                          [Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Pany")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Pany")))))
                                                      [],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Pany")))))
                                                          [],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "Pany")))))
                                                              [],
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "explorerProg"))
                                                                      («namespace».Short (implode (lit "Pvar")))))
                                                                  [ast.Lit (StrLit (implode (lit "bytes")))],
                                                                Con (some («namespace».Short (implode (lit "::"))))
                                                                  [Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short (implode (lit "Pvar")))))
                                                                      [ast.Lit (StrLit (implode (lit "words")))],
                                                                    Con (some («namespace».Short (implode (lit "[]"))))
                                                                      []]]]]]]],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "Let")))))
                                          [Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "None_1")))))
                                              [],
                                            Con (some («namespace».Short (implode (lit "None")))) [],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "App")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Src")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Eval")))))
                                                      []],
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Var_local")))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "None_1")))))
                                                          [],
                                                        ast.Lit (StrLit (implode (lit "bytes")))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "words")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Let")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Con (some («namespace».Short (implode (lit "Some"))))
                                                  [ast.Lit (StrLit (implode (lit "r")))],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Globalvarlookup")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "App")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "El")))))
                                                      [ast.Lit (IntLit (int_of_num 0))],
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Var_local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            ast.Lit (StrLit (implode (lit "r")))],
                                                        Con (some («namespace».Short (implode (lit "[]")))) []]]]]],
                                    Con (some («namespace».Short (implode (lit "[]")))) []]])
                            (ast.If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v31"))),
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Env_id")))))
                                    []])
                              (Mat (Ident («namespace».Short (implode (lit "v30"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "App")))))
                                      [Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "None_1")))))
                                          [],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "El")))))
                                          [ast.Lit (IntLit (int_of_num 0))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                                    Ident («namespace».Short (implode (lit "v58")))],
                                                Ident («namespace».Short (implode (lit "v59")))],
                                            Ident («namespace».Short (implode (lit "v30")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                                    Mat (Ident («namespace».Short (implode (lit "v25"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat
                                            (App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_to_flat_compile_exps"))),
                                                        Ident («namespace».Short (implode (lit "v58")))],
                                                    Ident («namespace».Short (implode (lit "v59")))],
                                                Ident («namespace».Short (implode (lit "v30")))])
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "Var_local")))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "None_1")))))
                                                      [],
                                                    ast.Lit (StrLit (implode []))]),
                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                  [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
                                                Ident («namespace».Short (implode (lit "v22"))))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "App")))))
                                            [Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "None_1")))))
                                                [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "El")))))
                                                [ast.Lit (IntLit (int_of_num 0))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Short
                                                              (implode (lit "source_to_flat_compile_exps"))),
                                                          Ident («namespace».Short (implode (lit "v58")))],
                                                      Ident («namespace».Short (implode (lit "v59")))],
                                                  Ident («namespace».Short (implode (lit "v30")))]])])])
                              (Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_astop_to_flatop"))),
                                      Ident («namespace».Short (implode (lit "v31")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])))),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v29"))],
                        Mat (Ident («namespace».Short (implode (lit "v29"))))
                          [(Pcon none [Pvar (implode (lit "v28")), Pvar (implode (lit "v27"))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "source_to_flat_inline_app"))),
                                          Ident («namespace».Short (implode (lit "v28")))],
                                      Ident («namespace».Short (implode (lit "v27")))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                              Ident («namespace».Short (implode (lit "v58")))],
                                          Ident («namespace».Short (implode (lit "v59")))],
                                      Ident («namespace».Short (implode (lit "v30")))]])])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                    [Pvar (implode (lit "v34")), Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                  Mat (Ident («namespace».Short (implode (lit "v34"))))
                    [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Andalso")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Lt) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]]),
                      (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Orelse")))))
                          [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v33")))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                App (Test (Compare Leq) IntT)
                                  [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v32")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                    [Pvar (implode (lit "v37")), Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v37")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v36")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v35")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                    [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v39")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                  Ident («namespace».Short (implode (lit "v58")))],
                              Ident («namespace».Short (implode (lit "v59")))],
                          Ident («namespace».Short (implode (lit "v38")))]]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                    [Pvar (implode (lit "v43")), Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                  Mat (Ident («namespace».Short (implode (lit "v43"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "None")))) [],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v41")))]]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v40"))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            Con (some («namespace».Short (implode (lit "Some"))))
                              [Ident («namespace».Short (implode (lit "v40")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v40"))),
                                            Ident («namespace».Short (implode (lit "v58")))]],
                                    Ident («namespace».Short (implode (lit "v59")))],
                                Ident («namespace».Short (implode (lit "v42")))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v58")))],
                                    App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short
                                                  (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                            App Opapp
                                              [Ident («namespace».Short (implode (lit "const"))),
                                                App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident («namespace».Short (implode (lit "namespace_nsbind"))),
                                                            Ident («namespace».Short (implode (lit "v40")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short (implode (lit "Local")))))
                                                          [Con
                                                              (some
                                                                («namespace».Long (implode (lit "explorerProg"))
                                                                  («namespace».Short (implode (lit "None_1")))))
                                                              [],
                                                            Ident («namespace».Short (implode (lit "v40")))]],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Long (implode (lit "from_labProg"))
                                                            («namespace».Short
                                                              (implode
                                                                (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                                                        Ident («namespace».Short (implode (lit "v59")))]]]],
                                        Ident («namespace».Short (implode (lit "v59")))]],
                                Ident («namespace».Short (implode (lit "v41")))]])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                    [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                  Let (some (implode (lit "v46")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                            Ident («namespace».Short (implode (lit "fst")))],
                        Ident («namespace».Short (implode (lit "v48")))])
                    (Let (some (implode (lit "v44")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "namespace_nsbindlist"))),
                              App Opapp
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "map")))),
                                      Fun (implode (lit "v45"))
                                        (Con none
                                          [Ident («namespace».Short (implode (lit "v45"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "from_labProg"))
                                                  («namespace».Short (implode (lit "Local")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "explorerProg"))
                                                      («namespace».Short (implode (lit "None_1")))))
                                                  [],
                                                Ident («namespace».Short (implode (lit "v45")))]])],
                                  Ident («namespace».Short (implode (lit "v46")))]],
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                              Ident («namespace».Short (implode (lit "v59")))]])
                      (Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Letrec")))))
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_join_all_names"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v48")))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                      Ident («namespace».Short (implode (lit "v58")))],
                                  App Opapp
                                    [App Opapp
                                        [Ident
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short
                                                (implode (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "const"))),
                                              Ident («namespace».Short (implode (lit "v44")))]],
                                      Ident («namespace».Short (implode (lit "v59")))]],
                              Ident («namespace».Short (implode (lit "v47")))]]))),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                    [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v50")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                    [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v52")))]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                    [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                  Mat
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "source_to_flat_open_compile_env"))),
                            Ident («namespace».Short (implode (lit "v55")))],
                        Ident («namespace».Short (implode (lit "v59")))])
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Con
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "None_1")))))
                              [],
                            ast.Lit (StrLit (implode []))]),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v53"))],
                        App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                    Ident («namespace».Short (implode (lit "v58")))],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "source_to_flat_extend_env"))),
                                        Ident («namespace».Short (implode (lit "v53")))],
                                    Ident («namespace».Short (implode (lit "v59")))]],
                            Ident («namespace».Short (implode (lit "v54")))])]),
                (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                    [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                              Ident («namespace».Short (implode (lit "v58")))],
                          Ident («namespace».Short (implode (lit "v59")))],
                      Ident («namespace».Short (implode (lit "v57")))])]))),
      (implode (lit "source_to_flat_compile_exps"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_compile_exps"))),
                                  Ident («namespace».Short (implode (lit "v3")))],
                              Ident («namespace».Short (implode (lit "v4")))],
                          Ident («namespace».Short (implode (lit "v1")))]])]))),
      (implode (lit "source_to_flat_compile_pes"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Let (some (implode (lit "v2")))
                          (App Opapp
                            [Ident («namespace».Short (implode (lit "ast_pat_bindings"))),
                              Ident («namespace».Short (implode (lit "v4")))])
                          (Let (some (implode (lit "v1")))
                            (App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "source_to_flat_pat_tups"))),
                                    Con
                                      (some
                                        («namespace».Long (implode (lit "explorerProg"))
                                          («namespace».Short (implode (lit "None_1")))))
                                      []],
                                Ident («namespace».Short (implode (lit "v2")))])
                            (Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pat"))),
                                            Ident («namespace».Short (implode (lit "v8")))],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_compile_exp"))),
                                                Ident («namespace».Short (implode (lit "v7")))],
                                            App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_labProg"))
                                                        («namespace».Short
                                                          (implode
                                                            (lit "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                    App Opapp
                                                      [Ident («namespace».Short (implode (lit "const"))),
                                                        App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode (lit "namespace_nsbindlist"))),
                                                                Ident («namespace».Short (implode (lit "v1")))],
                                                            App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "from_labProg"))
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                Ident («namespace».Short (implode (lit "v8")))]]]],
                                                Ident («namespace».Short (implode (lit "v8")))]],
                                        Ident («namespace».Short (implode (lit "v3")))]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "source_to_flat_compile_pes"))),
                                            Ident («namespace».Short (implode (lit "v7")))],
                                        Ident («namespace».Short (implode (lit "v8")))],
                                    Ident («namespace».Short (implode (lit "v5")))]])))])]))),
      (implode (lit "source_to_flat_compile_funs"), implode (lit "v7"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                  Mat (Ident («namespace».Short (implode (lit "v6"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con none
                                    [Ident («namespace».Short (implode (lit "v4"))),
                                      Con none
                                        [Ident («namespace».Short (implode (lit "v2"))),
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short
                                                          (implode (lit "source_to_flat_compile_exp"))),
                                                      Con (some («namespace».Short (implode (lit "::"))))
                                                        [Ident («namespace».Short (implode (lit "v4"))),
                                                          Ident («namespace».Short (implode (lit "v7")))]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeenvironmentseldefv_fupd")))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "namespace_nsbind"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Local")))))
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "None_1")))))
                                                                            [],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v2")))]],
                                                                  App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "from_labProg"))
                                                                          («namespace».Short
                                                                            (implode
                                                                              (lit
                                                                                "source_to_flat_recordtypeenvironmentseldefv")))),
                                                                      Ident
                                                                        («namespace».Short (implode (lit "v8")))]]]],
                                                      Ident («namespace».Short (implode (lit "v8")))]],
                                              Ident («namespace».Short (implode (lit "v1")))]]],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_compile_funs"))),
                                              Ident («namespace».Short (implode (lit "v7")))],
                                          Ident («namespace».Short (implode (lit "v8")))],
                                      Ident («namespace».Short (implode (lit "v5")))]])])])])))]
    (implode (lit "source_to_flat_compile_pes"))

/- HOL4: from_cakeProg_env_41 =
  write «source_to_flat_compile_exp» source_to_flat_compile_exp_v
    (write «source_to_flat_compile_exps» source_to_flat_compile_exps_v
       (write «source_to_flat_compile_pes» source_to_flat_compile_pes_v
          (write «source_to_flat_compile_funs» source_to_flat_compile_funs_v from_cakeProg_env_40))) -/
def from_cakeProg_env_41 : sem_env v :=
  write (implode (lit "source_to_flat_compile_exp")) source_to_flat_compile_exp_v
    (write (implode (lit "source_to_flat_compile_exps")) source_to_flat_compile_exps_v
      (write (implode (lit "source_to_flat_compile_pes")) source_to_flat_compile_pes_v
        (write (implode (lit "source_to_flat_compile_funs")) source_to_flat_compile_funs_v from_cakeProg_env_40)))

/- HOL4: namespace_alist_to_ns_v =
  Closure (merge_env from_cakeProg_env_41 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Con (SOME (Long «from_labProg» (Short «Bind_1»))) [Var (Short «v1»); Con (SOME (Short «[]»)) []]) -/
def namespace_alist_to_ns_v : v :=
  Closure (merge_env from_cakeProg_env_41 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
      [Ident («namespace».Short (implode (lit "v1"))), Con (some («namespace».Short (implode (lit "[]")))) []])

/- HOL4: from_cakeProg_env_42 = write «namespace_alist_to_ns» namespace_alist_to_ns_v from_cakeProg_env_41 -/
def from_cakeProg_env_42 : sem_env v :=
  write (implode (lit "namespace_alist_to_ns")) namespace_alist_to_ns_v from_cakeProg_env_41

/- HOL4: source_to_flat_alloc_defs_v =
  Recclosure (merge_env from_cakeProg_env_42 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_alloc_defs»,«v3»,
      Fun «v4»
        (Fun «v5»
           (Mat (Var (Short «v5»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                Con (SOME (Short «::»))
                  [Con NONE
                     [Var (Short «v2»);
                      Con (SOME (Long «from_labProg» (Short «Glob»)))
                        [Var (Short «source_to_flat_om_tra»); Var (Short «v4»);
                         Con (SOME (Long «from_labProg» (Short «Noinfo»))) []]];
                   App Opapp
                     [App Opapp
                        [App Opapp
                           [Var (Short «source_to_flat_alloc_defs»);
                            App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                         App (Arith Add IntT) [Var (Short «v4»); Lit (IntLit 1)]]; Var (Short «v1»)]])])))]
    «source_to_flat_alloc_defs» -/
def source_to_flat_alloc_defs_v : v :=
  Recclosure (merge_env from_cakeProg_env_42 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_alloc_defs"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Fun (implode (lit "v5"))
            (Mat (Ident («namespace».Short (implode (lit "v5"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Con none
                        [Ident («namespace».Short (implode (lit "v2"))),
                          Con
                            (some
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "Glob")))))
                            [Ident («namespace».Short (implode (lit "source_to_flat_om_tra"))),
                              Ident («namespace».Short (implode (lit "v4"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "from_labProg"))
                                    («namespace».Short (implode (lit "Noinfo")))))
                                []]],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "source_to_flat_alloc_defs"))),
                                  App (Arith ast.Add IntT)
                                    [Ident («namespace».Short (implode (lit "v3"))), ast.Lit (IntLit (int_of_num 1))]],
                              App (Arith ast.Add IntT)
                                [Ident («namespace».Short (implode (lit "v4"))), ast.Lit (IntLit (int_of_num 1))]],
                          Ident («namespace».Short (implode (lit "v1")))]])])))]
    (implode (lit "source_to_flat_alloc_defs"))

/- HOL4: from_cakeProg_env_43 = write «source_to_flat_alloc_defs» source_to_flat_alloc_defs_v from_cakeProg_env_42 -/
def from_cakeProg_env_43 : sem_env v :=
  write (implode (lit "source_to_flat_alloc_defs")) source_to_flat_alloc_defs_v from_cakeProg_env_42

/- HOL4: source_to_flat_inline_op_v =
  Closure (merge_env from_cakeProg_env_43 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Opapp»))) []]])
       (Log Andalso (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Eval»))) []]])
          (Log Andalso
             (App (Arith Not BoolT)
                [App Equality
                   [Var (Short «v1»);
                    Con (SOME (Long «Ast» (Short «Thunkop»))) [Con (SOME (Long «Ast» (Short «Forcethunk»))) []]]])
             (Log Andalso
                (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Ptreq»))) []]])
                (Log Andalso
                   (App (Arith Not BoolT)
                      [App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Aallocempty»))) []]])
                   (App (Arith Not BoolT) [App Equality [Var (Short «v1»); Con (SOME (Long «Ast» (Short «Env_id»))) []]])))))) -/
def source_to_flat_inline_op_v : v :=
  Closure (merge_env from_cakeProg_env_43 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Log Andalso
      (App (Arith ast.Not BoolT)
        [App Equality
            [Ident («namespace».Short (implode (lit "v1"))),
              Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opapp"))))) []]])
      (Log Andalso
        (App (Arith ast.Not BoolT)
          [App Equality
              [Ident («namespace».Short (implode (lit "v1"))),
                Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Eval"))))) []]])
        (Log Andalso
          (App (Arith ast.Not BoolT)
            [App Equality
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Thunkop")))))
                    [Con
                        (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Forcethunk")))))
                        []]]])
          (Log Andalso
            (App (Arith ast.Not BoolT)
              [App Equality
                  [Ident («namespace».Short (implode (lit "v1"))),
                    Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ptreq")))))
                      []]])
            (Log Andalso
              (App (Arith ast.Not BoolT)
                [App Equality
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Aallocempty")))))
                        []]])
              (App (Arith ast.Not BoolT)
                [App Equality
                    [Ident («namespace».Short (implode (lit "v1"))),
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Env_id")))))
                        []]]))))))

/- HOL4: from_cakeProg_env_44 = write «source_to_flat_inline_op» source_to_flat_inline_op_v from_cakeProg_env_43 -/
def from_cakeProg_env_44 : sem_env v :=
  write (implode (lit "source_to_flat_inline_op")) source_to_flat_inline_op_v from_cakeProg_env_43

/- HOL4: <pretty text omitted: 132507 term nodes> -/
def source_to_flat_exp_info_v : v :=
  Closure (merge_env from_cakeProg_env_44 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v363"))
    (Mat (Ident («namespace».Short (implode (lit "v363"))))
      [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
            [Pvar (implode (lit "v1"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
            [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
            [Pvar (implode (lit "v10"))],
          Mat (Ident («namespace».Short (implode (lit "v10"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                  [Pvar (implode (lit "v4"))],
                ast.If
                  (App Opapp
                    [Ident
                        («namespace».Long (implode (lit "from_bvlProg"))
                          («namespace».Short (implode (lit "backend_common_small_enough_int")))),
                      Ident («namespace».Short (implode (lit "v4")))])
                  (Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Infolit")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                        [Ident («namespace».Short (implode (lit "v4")))]])
                  (Con
                    (some
                      («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                    [])),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Char")))))
                  [Pvar (implode (lit "v5"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Strlit")))))
                  [Pvar (implode (lit "v6"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                  [Pvar (implode (lit "v7"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Infolit")))))
                  [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word8")))))
                      [Ident («namespace».Short (implode (lit "v7")))]]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Word64")))))
                  [Pvar (implode (lit "v8"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Float64")))))
                  [Pvar (implode (lit "v9"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  [])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
            [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
            [Pvar (implode (lit "v13"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
            [Pvar (implode (lit "v339")), Pvar (implode (lit "v338"))],
          Mat (Ident («namespace».Short (implode (lit "v338"))))
            [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v14"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v17"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                  [Pvar (implode (lit "v20"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v275")), Pvar (implode (lit "v274"))],
                Mat (Ident («namespace».Short (implode (lit "v274"))))
                  [(Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                        [Pvar (implode (lit "v21"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                        [Pvar (implode (lit "v23")), Pvar (implode (lit "v22"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                        [Pvar (implode (lit "v24"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                        [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                        [Pvar (implode (lit "v27"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                        [Pvar (implode (lit "v174")), Pvar (implode (lit "v173"))],
                      Mat (Ident («namespace».Short (implode (lit "v173"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v28"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v30")), Pvar (implode (lit "v29"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v31"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Pvar (implode (lit "v34"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v36")), Pvar (implode (lit "v35"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v151")), Pvar (implode (lit "v150"))],
                            Mat (Ident («namespace».Short (implode (lit "v150"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "v149")), Pvar (implode (lit "v148"))],
                                  Mat (Ident («namespace».Short (implode (lit "v149"))))
                                    [(Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Raise")))))
                                          [Pvar (implode (lit "v37"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Handle")))))
                                          [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lit")))))
                                          [Pvar (implode (lit "v40"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Con")))))
                                          [Pvar (implode (lit "v42")), Pvar (implode (lit "v41"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Ident")))))
                                          [Pvar (implode (lit "v122"))],
                                        Mat (Ident («namespace».Short (implode (lit "v122"))))
                                          [(Pcon
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Short")))))
                                                [Pvar (implode (lit "v119"))],
                                              Mat (Ident («namespace».Short (implode (lit "v148"))))
                                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                                      [Pvar (implode (lit "v118")), Pvar (implode (lit "v117"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v118"))))
                                                      [(Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Raise")))))
                                                            [Pvar (implode (lit "v43"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Handle")))))
                                                            [Pvar (implode (lit "v45")), Pvar (implode (lit "v44"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lit")))))
                                                            [Pvar (implode (lit "v46"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Con")))))
                                                            [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Ident")))))
                                                            [Pvar (implode (lit "v91"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v91"))))
                                                            [(Pcon
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Short")))))
                                                                  [Pvar (implode (lit "v88"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v117"))))
                                                                  [(Pcon (some («namespace».Short (implode (lit "[]"))))
                                                                        [],
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "from_labProg"))
                                                                            («namespace».Short
                                                                              (implode (lit "Noinfo")))))
                                                                        []),
                                                                    (Pcon
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Pvar (implode (lit "v87")),
                                                                          Pvar (implode (lit "v86"))],
                                                                      Mat
                                                                        (Ident
                                                                          («namespace».Short (implode (lit "v87"))))
                                                                        [(Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Raise")))))
                                                                              [Pvar (implode (lit "v49"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Handle")))))
                                                                              [Pvar (implode (lit "v51")),
                                                                                Pvar (implode (lit "v50"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Lit")))))
                                                                              [Pvar (implode (lit "v52"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Con")))))
                                                                              [Pvar (implode (lit "v54")),
                                                                                Pvar (implode (lit "v53"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Ident")))))
                                                                              [Pvar (implode (lit "v60"))],
                                                                            Mat
                                                                              (Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v60"))))
                                                                              [(Pcon
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Short")))))
                                                                                    [Pvar (implode (lit "v57"))],
                                                                                  Mat
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v86"))))
                                                                                    [(Pcon
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "[]"))))
                                                                                          [],
                                                                                        ast.If
                                                                                          (Log Andalso
                                                                                            (Log Andalso
                                                                                              (Log Andalso
                                                                                                (Log Andalso
                                                                                                  (App
                                                                                                    (Test ast.Equal
                                                                                                      StrT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v119"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v339")))])
                                                                                                  (App
                                                                                                    (Test ast.Equal
                                                                                                      StrT)
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v88"))),
                                                                                                      Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v275")))]))
                                                                                                (App
                                                                                                  (Test ast.Equal StrT)
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v57"))),
                                                                                                    Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v174")))]))
                                                                                              (App Opapp
                                                                                                [Ident
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit "List"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "all_distinct")))),
                                                                                                  Con
                                                                                                    (some
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "::"))))
                                                                                                    [Ident
                                                                                                        («namespace».Short
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "v339"))),
                                                                                                      Con
                                                                                                        (some
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "::"))))
                                                                                                        [Ident
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "v275"))),
                                                                                                          Con
                                                                                                            (some
                                                                                                              («namespace».Short
                                                                                                                (implode
                                                                                                                  (lit
                                                                                                                    "::"))))
                                                                                                            [Ident
                                                                                                                («namespace».Short
                                                                                                                  (implode
                                                                                                                    (lit
                                                                                                                      "v174"))),
                                                                                                              Con
                                                                                                                (some
                                                                                                                  («namespace».Short
                                                                                                                    (implode
                                                                                                                      (lit
                                                                                                                        "[]"))))
                                                                                                                []]]]]))
                                                                                            (App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "source_to_flat_inline_op"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v151")))]))
                                                                                          (Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Infoprim")))))
                                                                                            [ast.Lit
                                                                                                (IntLit (int_of_num 3)),
                                                                                              Ident
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "v151")))])
                                                                                          (Con
                                                                                            (some
                                                                                              («namespace».Long
                                                                                                (implode
                                                                                                  (lit "from_labProg"))
                                                                                                («namespace».Short
                                                                                                  (implode
                                                                                                    (lit "Noinfo")))))
                                                                                            [])),
                                                                                      (Pcon
                                                                                          (some
                                                                                            («namespace».Short
                                                                                              (implode (lit "::"))))
                                                                                          [Pvar (implode (lit "v56")),
                                                                                            Pvar (implode (lit "v55"))],
                                                                                        Con
                                                                                          (some
                                                                                            («namespace».Long
                                                                                              (implode
                                                                                                (lit "from_labProg"))
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit "Noinfo")))))
                                                                                          [])]),
                                                                                (Pcon
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "Ast"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Long")))))
                                                                                    [Pvar (implode (lit "v59")),
                                                                                      Pvar (implode (lit "v58"))],
                                                                                  Con
                                                                                    (some
                                                                                      («namespace».Long
                                                                                        (implode (lit "from_labProg"))
                                                                                        («namespace».Short
                                                                                          (implode (lit "Noinfo")))))
                                                                                    [])]),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Fun")))))
                                                                              [Pvar (implode (lit "v62")),
                                                                                Pvar (implode (lit "v61"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "App")))))
                                                                              [Pvar (implode (lit "v64")),
                                                                                Pvar (implode (lit "v63"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Log")))))
                                                                              [Pvar (implode (lit "v67")),
                                                                                Pvar (implode (lit "v66")),
                                                                                Pvar (implode (lit "v65"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "If")))))
                                                                              [Pvar (implode (lit "v70")),
                                                                                Pvar (implode (lit "v69")),
                                                                                Pvar (implode (lit "v68"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Mat")))))
                                                                              [Pvar (implode (lit "v72")),
                                                                                Pvar (implode (lit "v71"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Let")))))
                                                                              [Pvar (implode (lit "v75")),
                                                                                Pvar (implode (lit "v74")),
                                                                                Pvar (implode (lit "v73"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Letrec")))))
                                                                              [Pvar (implode (lit "v77")),
                                                                                Pvar (implode (lit "v76"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Tannot")))))
                                                                              [Pvar (implode (lit "v79")),
                                                                                Pvar (implode (lit "v78"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Lannot")))))
                                                                              [Pvar (implode (lit "v81")),
                                                                                Pvar (implode (lit "v80"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Open")))))
                                                                              [Pvar (implode (lit "v83")),
                                                                                Pvar (implode (lit "v82"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              []),
                                                                          (Pcon
                                                                              (some
                                                                                («namespace».Long (implode (lit "Ast"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Assert")))))
                                                                              [Pvar (implode (lit "v85")),
                                                                                Pvar (implode (lit "v84"))],
                                                                            Con
                                                                              (some
                                                                                («namespace».Long
                                                                                  (implode (lit "from_labProg"))
                                                                                  («namespace».Short
                                                                                    (implode (lit "Noinfo")))))
                                                                              [])])]),
                                                              (Pcon
                                                                  (some
                                                                    («namespace».Long (implode (lit "Ast"))
                                                                      («namespace».Short (implode (lit "Long")))))
                                                                  [Pvar (implode (lit "v90")),
                                                                    Pvar (implode (lit "v89"))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short (implode (lit "Noinfo")))))
                                                                  [])]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Fun")))))
                                                            [Pvar (implode (lit "v93")), Pvar (implode (lit "v92"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "App")))))
                                                            [Pvar (implode (lit "v95")), Pvar (implode (lit "v94"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Log")))))
                                                            [Pvar (implode (lit "v98")), Pvar (implode (lit "v97")),
                                                              Pvar (implode (lit "v96"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "If")))))
                                                            [Pvar (implode (lit "v101")), Pvar (implode (lit "v100")),
                                                              Pvar (implode (lit "v99"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Mat")))))
                                                            [Pvar (implode (lit "v103")), Pvar (implode (lit "v102"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Let")))))
                                                            [Pvar (implode (lit "v106")), Pvar (implode (lit "v105")),
                                                              Pvar (implode (lit "v104"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Letrec")))))
                                                            [Pvar (implode (lit "v108")), Pvar (implode (lit "v107"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Tannot")))))
                                                            [Pvar (implode (lit "v110")), Pvar (implode (lit "v109"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Lannot")))))
                                                            [Pvar (implode (lit "v112")), Pvar (implode (lit "v111"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Open")))))
                                                            [Pvar (implode (lit "v114")), Pvar (implode (lit "v113"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            []),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Assert")))))
                                                            [Pvar (implode (lit "v116")), Pvar (implode (lit "v115"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            [])])]),
                                            (Pcon
                                                (some
                                                  («namespace».Long (implode (lit "Ast"))
                                                    («namespace».Short (implode (lit "Long")))))
                                                [Pvar (implode (lit "v121")), Pvar (implode (lit "v120"))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "Noinfo")))))
                                                [])]),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Fun")))))
                                          [Pvar (implode (lit "v124")), Pvar (implode (lit "v123"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "App")))))
                                          [Pvar (implode (lit "v126")), Pvar (implode (lit "v125"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Log")))))
                                          [Pvar (implode (lit "v129")), Pvar (implode (lit "v128")),
                                            Pvar (implode (lit "v127"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "If")))))
                                          [Pvar (implode (lit "v132")), Pvar (implode (lit "v131")),
                                            Pvar (implode (lit "v130"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Mat")))))
                                          [Pvar (implode (lit "v134")), Pvar (implode (lit "v133"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Let")))))
                                          [Pvar (implode (lit "v137")), Pvar (implode (lit "v136")),
                                            Pvar (implode (lit "v135"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Letrec")))))
                                          [Pvar (implode (lit "v139")), Pvar (implode (lit "v138"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Tannot")))))
                                          [Pvar (implode (lit "v141")), Pvar (implode (lit "v140"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Lannot")))))
                                          [Pvar (implode (lit "v143")), Pvar (implode (lit "v142"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Open")))))
                                          [Pvar (implode (lit "v145")), Pvar (implode (lit "v144"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          []),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Assert")))))
                                          [Pvar (implode (lit "v147")), Pvar (implode (lit "v146"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          [])])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                              [Pvar (implode (lit "v154")), Pvar (implode (lit "v153")), Pvar (implode (lit "v152"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v157")), Pvar (implode (lit "v156")), Pvar (implode (lit "v155"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v159")), Pvar (implode (lit "v158"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v162")), Pvar (implode (lit "v161")), Pvar (implode (lit "v160"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v164")), Pvar (implode (lit "v163"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                              [Pvar (implode (lit "v166")), Pvar (implode (lit "v165"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                              [Pvar (implode (lit "v168")), Pvar (implode (lit "v167"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                              [Pvar (implode (lit "v170")), Pvar (implode (lit "v169"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                              [Pvar (implode (lit "v172")), Pvar (implode (lit "v171"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              [])]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                        [Pvar (implode (lit "v252")), Pvar (implode (lit "v251"))],
                      Mat (Ident («namespace».Short (implode (lit "v251"))))
                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon (some («namespace».Short (implode (lit "::"))))
                              [Pvar (implode (lit "v250")), Pvar (implode (lit "v249"))],
                            Mat (Ident («namespace».Short (implode (lit "v250"))))
                              [(Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Raise")))))
                                    [Pvar (implode (lit "v175"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Handle")))))
                                    [Pvar (implode (lit "v177")), Pvar (implode (lit "v176"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lit")))))
                                    [Pvar (implode (lit "v178"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Con")))))
                                    [Pvar (implode (lit "v180")), Pvar (implode (lit "v179"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Ident")))))
                                    [Pvar (implode (lit "v223"))],
                                  Mat (Ident («namespace».Short (implode (lit "v223"))))
                                    [(Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Short")))))
                                          [Pvar (implode (lit "v220"))],
                                        Mat (Ident («namespace».Short (implode (lit "v249"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "from_labProg"))
                                                    («namespace».Short (implode (lit "Noinfo")))))
                                                []),
                                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                                [Pvar (implode (lit "v219")), Pvar (implode (lit "v218"))],
                                              Mat (Ident («namespace».Short (implode (lit "v219"))))
                                                [(Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Pvar (implode (lit "v181"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Handle")))))
                                                      [Pvar (implode (lit "v183")), Pvar (implode (lit "v182"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lit")))))
                                                      [Pvar (implode (lit "v184"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Con")))))
                                                      [Pvar (implode (lit "v186")), Pvar (implode (lit "v185"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Ident")))))
                                                      [Pvar (implode (lit "v192"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v192"))))
                                                      [(Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Short")))))
                                                            [Pvar (implode (lit "v189"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v218"))))
                                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                                ast.If
                                                                  (Log Andalso
                                                                    (Log Andalso
                                                                      (Log Andalso
                                                                        (App (Test ast.Equal StrT)
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v220"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v339")))])
                                                                        (App (Test ast.Equal StrT)
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v189"))),
                                                                            Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v275")))]))
                                                                      (App (Arith ast.Not BoolT)
                                                                        [App (Test ast.Equal StrT)
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v339"))),
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v275")))]]))
                                                                    (App Opapp
                                                                      [Ident
                                                                          («namespace».Short
                                                                            (implode (lit "source_to_flat_inline_op"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v252")))]))
                                                                  (Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short (implode (lit "Infoprim")))))
                                                                    [ast.Lit (IntLit (int_of_num 2)),
                                                                      Ident («namespace».Short (implode (lit "v252")))])
                                                                  (Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "from_labProg"))
                                                                        («namespace».Short (implode (lit "Noinfo")))))
                                                                    [])),
                                                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                                                  [Pvar (implode (lit "v188")),
                                                                    Pvar (implode (lit "v187"))],
                                                                Con
                                                                  (some
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short (implode (lit "Noinfo")))))
                                                                  [])]),
                                                        (Pcon
                                                            (some
                                                              («namespace».Long (implode (lit "Ast"))
                                                                («namespace».Short (implode (lit "Long")))))
                                                            [Pvar (implode (lit "v191")), Pvar (implode (lit "v190"))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "from_labProg"))
                                                                («namespace».Short (implode (lit "Noinfo")))))
                                                            [])]),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Fun")))))
                                                      [Pvar (implode (lit "v194")), Pvar (implode (lit "v193"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "App")))))
                                                      [Pvar (implode (lit "v196")), Pvar (implode (lit "v195"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Log")))))
                                                      [Pvar (implode (lit "v199")), Pvar (implode (lit "v198")),
                                                        Pvar (implode (lit "v197"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "If")))))
                                                      [Pvar (implode (lit "v202")), Pvar (implode (lit "v201")),
                                                        Pvar (implode (lit "v200"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Mat")))))
                                                      [Pvar (implode (lit "v204")), Pvar (implode (lit "v203"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Let")))))
                                                      [Pvar (implode (lit "v207")), Pvar (implode (lit "v206")),
                                                        Pvar (implode (lit "v205"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Letrec")))))
                                                      [Pvar (implode (lit "v209")), Pvar (implode (lit "v208"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Tannot")))))
                                                      [Pvar (implode (lit "v211")), Pvar (implode (lit "v210"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Lannot")))))
                                                      [Pvar (implode (lit "v213")), Pvar (implode (lit "v212"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Open")))))
                                                      [Pvar (implode (lit "v215")), Pvar (implode (lit "v214"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      []),
                                                  (Pcon
                                                      (some
                                                        («namespace».Long (implode (lit "Ast"))
                                                          («namespace».Short (implode (lit "Assert")))))
                                                      [Pvar (implode (lit "v217")), Pvar (implode (lit "v216"))],
                                                    Con
                                                      (some
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short (implode (lit "Noinfo")))))
                                                      [])])]),
                                      (Pcon
                                          (some
                                            («namespace».Long (implode (lit "Ast"))
                                              («namespace».Short (implode (lit "Long")))))
                                          [Pvar (implode (lit "v222")), Pvar (implode (lit "v221"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          [])]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Fun")))))
                                    [Pvar (implode (lit "v225")), Pvar (implode (lit "v224"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "App")))))
                                    [Pvar (implode (lit "v227")), Pvar (implode (lit "v226"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Log")))))
                                    [Pvar (implode (lit "v230")), Pvar (implode (lit "v229")),
                                      Pvar (implode (lit "v228"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                                    [Pvar (implode (lit "v233")), Pvar (implode (lit "v232")),
                                      Pvar (implode (lit "v231"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Mat")))))
                                    [Pvar (implode (lit "v235")), Pvar (implode (lit "v234"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Let")))))
                                    [Pvar (implode (lit "v238")), Pvar (implode (lit "v237")),
                                      Pvar (implode (lit "v236"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Letrec")))))
                                    [Pvar (implode (lit "v240")), Pvar (implode (lit "v239"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Tannot")))))
                                    [Pvar (implode (lit "v242")), Pvar (implode (lit "v241"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Lannot")))))
                                    [Pvar (implode (lit "v244")), Pvar (implode (lit "v243"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Open")))))
                                    [Pvar (implode (lit "v246")), Pvar (implode (lit "v245"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    []),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Assert")))))
                                    [Pvar (implode (lit "v248")), Pvar (implode (lit "v247"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    [])])]),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                        [Pvar (implode (lit "v255")), Pvar (implode (lit "v254")), Pvar (implode (lit "v253"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                        [Pvar (implode (lit "v258")), Pvar (implode (lit "v257")), Pvar (implode (lit "v256"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                        [Pvar (implode (lit "v260")), Pvar (implode (lit "v259"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                        [Pvar (implode (lit "v263")), Pvar (implode (lit "v262")), Pvar (implode (lit "v261"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                        [Pvar (implode (lit "v265")), Pvar (implode (lit "v264"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                        [Pvar (implode (lit "v267")), Pvar (implode (lit "v266"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                        [Pvar (implode (lit "v269")), Pvar (implode (lit "v268"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                        [Pvar (implode (lit "v271")), Pvar (implode (lit "v270"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                        [Pvar (implode (lit "v273")), Pvar (implode (lit "v272"))],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        [])]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v316")), Pvar (implode (lit "v315"))],
                Mat (Ident («namespace».Short (implode (lit "v315"))))
                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "Noinfo")))))
                        []),
                    (Pcon (some («namespace».Short (implode (lit "::"))))
                        [Pvar (implode (lit "v314")), Pvar (implode (lit "v313"))],
                      Mat (Ident («namespace».Short (implode (lit "v314"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Raise")))))
                              [Pvar (implode (lit "v276"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Handle")))))
                              [Pvar (implode (lit "v278")), Pvar (implode (lit "v277"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lit")))))
                              [Pvar (implode (lit "v279"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Con")))))
                              [Pvar (implode (lit "v281")), Pvar (implode (lit "v280"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Ident")))))
                              [Pvar (implode (lit "v287"))],
                            Mat (Ident («namespace».Short (implode (lit "v287"))))
                              [(Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Short")))))
                                    [Pvar (implode (lit "v284"))],
                                  Mat (Ident («namespace».Short (implode (lit "v313"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        ast.If
                                          (Log Andalso
                                            (App (Test ast.Equal StrT)
                                              [Ident («namespace».Short (implode (lit "v284"))),
                                                Ident («namespace».Short (implode (lit "v339")))])
                                            (App Opapp
                                              [Ident («namespace».Short (implode (lit "source_to_flat_inline_op"))),
                                                Ident («namespace».Short (implode (lit "v316")))]))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Infoprim")))))
                                            [ast.Lit (IntLit (int_of_num 1)),
                                              Ident («namespace».Short (implode (lit "v316")))])
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Noinfo")))))
                                            [])),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "v283")), Pvar (implode (lit "v282"))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "from_labProg"))
                                              («namespace».Short (implode (lit "Noinfo")))))
                                          [])]),
                                (Pcon
                                    (some
                                      («namespace».Long (implode (lit "Ast"))
                                        («namespace».Short (implode (lit "Long")))))
                                    [Pvar (implode (lit "v286")), Pvar (implode (lit "v285"))],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "from_labProg"))
                                        («namespace».Short (implode (lit "Noinfo")))))
                                    [])]),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Fun")))))
                              [Pvar (implode (lit "v289")), Pvar (implode (lit "v288"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
                              [Pvar (implode (lit "v291")), Pvar (implode (lit "v290"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                              [Pvar (implode (lit "v294")), Pvar (implode (lit "v293")), Pvar (implode (lit "v292"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                              [Pvar (implode (lit "v297")), Pvar (implode (lit "v296")), Pvar (implode (lit "v295"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                              [Pvar (implode (lit "v299")), Pvar (implode (lit "v298"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                              [Pvar (implode (lit "v302")), Pvar (implode (lit "v301")), Pvar (implode (lit "v300"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                              [Pvar (implode (lit "v304")), Pvar (implode (lit "v303"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                              [Pvar (implode (lit "v306")), Pvar (implode (lit "v305"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                              [Pvar (implode (lit "v308")), Pvar (implode (lit "v307"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                              [Pvar (implode (lit "v310")), Pvar (implode (lit "v309"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              []),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                              [Pvar (implode (lit "v312")), Pvar (implode (lit "v311"))],
                            Con
                              (some
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "Noinfo")))))
                              [])])]),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
                  [Pvar (implode (lit "v319")), Pvar (implode (lit "v318")), Pvar (implode (lit "v317"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v322")), Pvar (implode (lit "v321")), Pvar (implode (lit "v320"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v324")), Pvar (implode (lit "v323"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v327")), Pvar (implode (lit "v326")), Pvar (implode (lit "v325"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v329")), Pvar (implode (lit "v328"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
                  [Pvar (implode (lit "v331")), Pvar (implode (lit "v330"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
                  [Pvar (implode (lit "v333")), Pvar (implode (lit "v332"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
                  [Pvar (implode (lit "v335")), Pvar (implode (lit "v334"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  []),
              (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
                  [Pvar (implode (lit "v337")), Pvar (implode (lit "v336"))],
                Con
                  (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
                  [])]),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "App")))))
            [Pvar (implode (lit "v341")), Pvar (implode (lit "v340"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Log")))))
            [Pvar (implode (lit "v344")), Pvar (implode (lit "v343")), Pvar (implode (lit "v342"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "If")))))
            [Pvar (implode (lit "v347")), Pvar (implode (lit "v346")), Pvar (implode (lit "v345"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Mat")))))
            [Pvar (implode (lit "v349")), Pvar (implode (lit "v348"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Let")))))
            [Pvar (implode (lit "v352")), Pvar (implode (lit "v351")), Pvar (implode (lit "v350"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Letrec")))))
            [Pvar (implode (lit "v354")), Pvar (implode (lit "v353"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Tannot")))))
            [Pvar (implode (lit "v356")), Pvar (implode (lit "v355"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Lannot")))))
            [Pvar (implode (lit "v358")), Pvar (implode (lit "v357"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Open")))))
            [Pvar (implode (lit "v360")), Pvar (implode (lit "v359"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo"))))) []),
        (Pcon (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Assert")))))
            [Pvar (implode (lit "v362")), Pvar (implode (lit "v361"))],
          Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Noinfo")))))
            [])])

/- HOL4: from_cakeProg_env_45 = write «source_to_flat_exp_info» source_to_flat_exp_info_v from_cakeProg_env_44 -/
def from_cakeProg_env_45 : sem_env v :=
  write (implode (lit "source_to_flat_exp_info")) source_to_flat_exp_info_v from_cakeProg_env_44

/- HOL4: source_to_flat_make_varls_v =
  Recclosure (merge_env from_cakeProg_env_45 (merge_env from_flatProg_env_54 init_env))
    [(«source_to_flat_make_varls»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v8»))
                 [(Pcon (SOME (Short «[]»)) [],
                   Con (SOME (Long «explorerProg» (Short «Con»)))
                     [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                      Con (SOME (Short «[]»)) []]);
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Mat (Var (Short «v3»))
                     [(Pcon (SOME (Short «[]»)) [],
                       Con (SOME (Long «explorerProg» (Short «App»)))
                         [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                          Con (SOME (Long «explorerProg» (Short «Globalvarinit»))) [Var (Short «v7»)];
                          Con (SOME (Short «::»))
                            [Con (SOME (Long «explorerProg» (Short «Var_local»)))
                               [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v4»)];
                             Con (SOME (Short «[]»)) []]]);
                      (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                       Con (SOME (Long «explorerProg» (Short «Let»)))
                         [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
                          Con (SOME (Long «explorerProg» (Short «App»)))
                            [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                             Con (SOME (Long «explorerProg» (Short «Globalvarinit»))) [Var (Short «v7»)];
                             Con (SOME (Short «::»))
                               [Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                  [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Var (Short «v4»)];
                                Con (SOME (Short «[]»)) []]];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp
                                     [Var (Short «source_to_flat_make_varls»);
                                      App (Arith Add IntT) [Var (Short «v5»); Lit (IntLit 1)]];
                                   Con (SOME (Long «explorerProg» (Short «None_1»))) []];
                                App (Arith Add IntT) [Var (Short «v7»); Lit (IntLit 1)]];
                             Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])]))))]
    «source_to_flat_make_varls» -/
def source_to_flat_make_varls_v : v :=
  Recclosure (merge_env from_cakeProg_env_45 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "source_to_flat_make_varls"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (Ident («namespace».Short (implode (lit "v8"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Con
                      (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                      [Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "None_1")))))
                          [],
                        Con (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "[]")))) []]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v3"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "Globalvarinit")))))
                                [Ident («namespace».Short (implode (lit "v7")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Var_local")))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "None_1")))))
                                        [],
                                      Ident («namespace».Short (implode (lit "v4")))],
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Let")))))
                            [Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "None_1")))))
                                [],
                              Con (some («namespace».Short (implode (lit "None")))) [],
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "App")))))
                                [Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "None_1")))))
                                    [],
                                  Con
                                    (some
                                      («namespace».Long (implode (lit "explorerProg"))
                                        («namespace».Short (implode (lit "Globalvarinit")))))
                                    [Ident («namespace».Short (implode (lit "v7")))],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Var_local")))))
                                        [Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            [],
                                          Ident («namespace».Short (implode (lit "v4")))],
                                      Con (some («namespace».Short (implode (lit "[]")))) []]],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "source_to_flat_make_varls"))),
                                              App (Arith ast.Add IntT)
                                                [Ident («namespace».Short (implode (lit "v5"))),
                                                  ast.Lit (IntLit (int_of_num 1))]],
                                          Con
                                            (some
                                              («namespace».Long (implode (lit "explorerProg"))
                                                («namespace».Short (implode (lit "None_1")))))
                                            []],
                                      App (Arith ast.Add IntT)
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          ast.Lit (IntLit (int_of_num 1))]],
                                  Con (some («namespace».Short (implode (lit "::"))))
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Ident («namespace».Short (implode (lit "v1")))]]])])]))))]
    (implode (lit "source_to_flat_make_varls"))

/- HOL4: from_cakeProg_env_46 = write «source_to_flat_make_varls» source_to_flat_make_varls_v from_cakeProg_env_45 -/
def from_cakeProg_env_46 : sem_env v :=
  write (implode (lit "source_to_flat_make_varls")) source_to_flat_make_varls_v from_cakeProg_env_45

/- HOL4: namespace_nssing_v =
  Closure (merge_env from_cakeProg_env_46 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «from_labProg» (Short «Bind_1»)))
          [Con (SOME (Short «::»)) [Con NONE [Var (Short «v1»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []];
           Con (SOME (Short «[]»)) []])) -/
def namespace_nssing_v : v :=
  Closure (merge_env from_cakeProg_env_46 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
        [Con (some («namespace».Short (implode (lit "::"))))
            [Con none [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Short (implode (lit "[]")))) []]))

/- HOL4: from_cakeProg_env_47 = write «namespace_nssing» namespace_nssing_v from_cakeProg_env_46 -/
def from_cakeProg_env_47 : sem_env v :=
  write (implode (lit "namespace_nssing")) namespace_nssing_v from_cakeProg_env_46

/- HOL4: namespace_nslift_v =
  Closure (merge_env from_cakeProg_env_47 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «from_labProg» (Short «Bind_1»)))
          [Con (SOME (Short «[]»)) [];
           Con (SOME (Short «::»)) [Con NONE [Var (Short «v2»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]])) -/
def namespace_nslift_v : v :=
  Closure (merge_env from_cakeProg_env_47 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con (some («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Bind_1")))))
        [Con (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "::"))))
            [Con none [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))],
              Con (some («namespace».Short (implode (lit "[]")))) []]]))

/- HOL4: from_cakeProg_env_48 = write «namespace_nslift» namespace_nslift_v from_cakeProg_env_47 -/
def from_cakeProg_env_48 : sem_env v :=
  write (implode (lit "namespace_nslift")) namespace_nslift_v from_cakeProg_env_47

/- HOL4: source_to_flat_lift_env_v =
  Closure (merge_env from_cakeProg_env_48 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment»)))
          [App Opapp
             [App Opapp [Var (Short «namespace_nslift»); Var (Short «v2»)];
              App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefc»)); Var (Short «v1»)]];
           App Opapp
             [App Opapp [Var (Short «namespace_nslift»); Var (Short «v2»)];
              App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironmentseldefv»)); Var (Short «v1»)]]])) -/
def source_to_flat_lift_env_v : v :=
  Closure (merge_env from_cakeProg_env_48 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (Con
        (some
          («namespace».Long (implode (lit "from_labProg")) («namespace».Short (implode (lit "Recordtypeenvironment")))))
        [App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "namespace_nslift"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefc")))),
                  Ident («namespace».Short (implode (lit "v1")))]],
          App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "namespace_nslift"))),
                  Ident («namespace».Short (implode (lit "v2")))],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "source_to_flat_recordtypeenvironmentseldefv")))),
                  Ident («namespace».Short (implode (lit "v1")))]]]))

/- HOL4: from_cakeProg_env_49 = write «source_to_flat_lift_env» source_to_flat_lift_env_v from_cakeProg_env_48 -/
def from_cakeProg_env_49 : sem_env v :=
  write (implode (lit "source_to_flat_lift_env")) source_to_flat_lift_env_v from_cakeProg_env_48

/- HOL4: source_to_flat_env_id_tuple_v =
  Closure (merge_env from_cakeProg_env_49 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «explorerProg» (Short «Con»)))
          [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «None»)) [];
           Con (SOME (Short «::»))
             [Con (SOME (Long «explorerProg» (Short «Lit»)))
                [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                 Con (SOME (Long «Ast» (Short «Intlit»))) [Var (Short «v1»)]];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Lit»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
                    Con (SOME (Long «Ast» (Short «Intlit»))) [Var (Short «v2»)]]; Con (SOME (Short «[]»)) []]]])) -/
def source_to_flat_env_id_tuple_v : v :=
  Closure (merge_env from_cakeProg_env_49 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
        [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1"))))) [],
          Con (some («namespace».Short (implode (lit "None")))) [],
          Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                    [],
                  Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                    [Ident («namespace».Short (implode (lit "v1")))]],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Intlit")))))
                        [Ident («namespace».Short (implode (lit "v2")))]],
                  Con (some («namespace».Short (implode (lit "[]")))) []]]]))

/- HOL4: from_cakeProg_env_50 = write «source_to_flat_env_id_tuple» source_to_flat_env_id_tuple_v from_cakeProg_env_49 -/
def from_cakeProg_env_50 : sem_env v :=
  write (implode (lit "source_to_flat_env_id_tuple")) source_to_flat_env_id_tuple_v from_cakeProg_env_49

end from_cakeProg
