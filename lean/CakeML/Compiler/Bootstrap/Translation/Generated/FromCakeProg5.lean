import CakeML.Compiler.Bootstrap.Translation.Generated.FromCakeProg4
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
/- HOL4: pattern_exh_default_row_v =
  Closure (merge_env from_cakeProg_env_150 (merge_env from_flatProg_env_54 init_env)) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
        (Pcon (SOME (Short «::»)) [Pvar «v8»; Pvar «v7»],
         Mat (Var (Short «v8»))
           [(Pcon (SOME (Short «Any»)) [],Con (SOME (Short «::»)) [Var (Short «v7»); Con (SOME (Short «[]»)) []]);
            (Pcon (SOME (Short «Cons»)) [Pvar «v2»; Pvar «v1»],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «Or_1»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «Lit»)) [Pvar «v5»],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «Ref»)) [Pvar «v6»],Con (SOME (Short «[]»)) [])])]) -/
def pattern_exh_default_row_v : v :=
  Closure (merge_env from_cakeProg_env_150 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
          Con (some («namespace».Short (implode (lit "[]")))) []),
        (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
          Mat (Ident («namespace».Short (implode (lit "v8"))))
            [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Ident («namespace».Short (implode (lit "v7"))),
                    Con (some («namespace».Short (implode (lit "[]")))) []]),
              (Pcon (some («namespace».Short (implode (lit "Cons"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                  [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v5"))],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v6"))],
                Con (some («namespace».Short (implode (lit "[]")))) [])])])

/- HOL4: from_cakeProg_env_151 = write «pattern_exh_default_row» pattern_exh_default_row_v from_cakeProg_env_150 -/
def from_cakeProg_env_151 : sem_env v :=
  write (implode (lit "pattern_exh_default_row")) pattern_exh_default_row_v from_cakeProg_env_150

/- HOL4: pattern_exh_default_mat_v =
  Recclosure (merge_env from_cakeProg_env_151 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_default_mat»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «pattern_exh_default_row»); Var (Short «v2»)];
             App Opapp [Var (Short «pattern_exh_default_mat»); Var (Short «v1»)]])])] «pattern_exh_default_mat» -/
def pattern_exh_default_mat_v : v :=
  Recclosure (merge_env from_cakeProg_env_151 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_default_mat"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_default_row"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_default_mat"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pattern_exh_default_mat"))

/- HOL4: from_cakeProg_env_152 = write «pattern_exh_default_mat» pattern_exh_default_mat_v from_cakeProg_env_151 -/
def from_cakeProg_env_152 : sem_env v :=
  write (implode (lit "pattern_exh_default_mat")) pattern_exh_default_mat_v from_cakeProg_env_151

/- HOL4: pattern_exh_anys_v =
  Recclosure (merge_env from_cakeProg_env_152 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_anys»,«v1»,
      If (App (Test Equal IntT) [Var (Short «v1»); Lit (IntLit 0)]) (Con (SOME (Short «[]»)) [])
        (Con (SOME (Short «::»))
           [Con (SOME (Short «Any»)) [];
            App Opapp [Var (Short «pattern_exh_anys»); App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 1)]]]))]
    «pattern_exh_anys» -/
def pattern_exh_anys_v : v :=
  Recclosure (merge_env from_cakeProg_env_152 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_anys"), implode (lit "v1"),
        ast.If
          (App (Test ast.Equal IntT) [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 0))])
          (Con (some («namespace».Short (implode (lit "[]")))) [])
          (Con (some («namespace».Short (implode (lit "::"))))
            [Con (some («namespace».Short (implode (lit "Any")))) [],
              App Opapp
                [Ident («namespace».Short (implode (lit "pattern_exh_anys"))),
                  App (Arith ast.Sub IntT)
                    [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 1))]]]))]
    (implode (lit "pattern_exh_anys"))

/- HOL4: from_cakeProg_env_153 = write «pattern_exh_anys» pattern_exh_anys_v from_cakeProg_env_152 -/
def from_cakeProg_env_153 : sem_env v :=
  write (implode (lit "pattern_exh_anys")) pattern_exh_anys_v from_cakeProg_env_152

/- HOL4: pattern_exh_ctor_arity_v =
  Closure (merge_env from_cakeProg_env_153 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Mat (Var (Short «v4»))
       [(Pcon (SOME (Short «Tagc»)) [Pvar «v2»; Pvar «v1»],Var (Short «v1»));
        (Pcon (SOME (Short «Tupc»)) [Pvar «v3»],Var (Short «v3»)); (Pcon (SOME (Short «Refc»)) [],Lit (IntLit 1))]) -/
def pattern_exh_ctor_arity_v : v :=
  Closure (merge_env from_cakeProg_env_153 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Mat (Ident («namespace».Short (implode (lit "v4"))))
      [(Pcon (some («namespace».Short (implode (lit "Tagc")))) [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
          Ident («namespace».Short (implode (lit "v1")))),
        (Pcon (some («namespace».Short (implode (lit "Tupc")))) [Pvar (implode (lit "v3"))],
          Ident («namespace».Short (implode (lit "v3")))),
        (Pcon (some («namespace».Short (implode (lit "Refc")))) [], ast.Lit (IntLit (int_of_num 1)))])

/- HOL4: from_cakeProg_env_154 = write «pattern_exh_ctor_arity» pattern_exh_ctor_arity_v from_cakeProg_env_153 -/
def from_cakeProg_env_154 : sem_env v :=
  write (implode (lit "pattern_exh_ctor_arity")) pattern_exh_ctor_arity_v from_cakeProg_env_153

/- HOL4: pattern_exh_spec_row_v =
  Closure (merge_env from_cakeProg_env_154 (merge_env from_flatProg_env_54 init_env)) «v10»
    (Fun «v11»
       (Mat (Var (Short «v11»))
          [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
           (Pcon (SOME (Short «::»)) [Pvar «v9»; Pvar «v8»],
            Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «Any»)) [],
                Con (SOME (Short «::»))
                  [App ListAppend
                     [App Opapp
                        [Var (Short «pattern_exh_anys»);
                         App Opapp [Var (Short «pattern_exh_ctor_arity»); Var (Short «v10»)]]; Var (Short «v8»)];
                   Con (SOME (Short «[]»)) []]);
               (Pcon (SOME (Short «Cons»)) [Pvar «v3»; Pvar «v2»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «None»)) [],
                    If
                      (App Equality
                         [Var (Short «v10»);
                          Con (SOME (Short «Tupc»)) [App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]]])
                      (Con (SOME (Short «::»))
                         [App ListAppend [Var (Short «v2»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []])
                      (Con (SOME (Short «[]»)) []));
                   (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                    If
                      (App Equality
                         [Var (Short «v10»);
                          Con (SOME (Short «Tagc»))
                            [App Opapp [Var (Short «fst»); Var (Short «v1»)];
                             App Opapp [Var (Long «List» (Short «length»)); Var (Short «v2»)]]])
                      (Con (SOME (Short «::»))
                         [App ListAppend [Var (Short «v2»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []])
                      (Con (SOME (Short «[]»)) []))]);
               (Pcon (SOME (Short «Or_1»)) [Pvar «v5»; Pvar «v4»],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «Lit»)) [Pvar «v6»],Con (SOME (Short «[]»)) []);
               (Pcon (SOME (Short «Ref»)) [Pvar «v7»],
                If (App Equality [Var (Short «v10»); Con (SOME (Short «Refc»)) []])
                  (Con (SOME (Short «::»))
                     [Con (SOME (Short «::»)) [Var (Short «v7»); Var (Short «v8»)]; Con (SOME (Short «[]»)) []])
                  (Con (SOME (Short «[]»)) []))])])) -/
def pattern_exh_spec_row_v : v :=
  Closure (merge_env from_cakeProg_env_154 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v10"))
    (Fun (implode (lit "v11"))
      (Mat (Ident («namespace».Short (implode (lit "v11"))))
        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
            Con (some («namespace».Short (implode (lit "[]")))) []),
          (Pcon (some («namespace».Short (implode (lit "::")))) [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
            Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App ListAppend
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "pattern_exh_anys"))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "pattern_exh_ctor_arity"))),
                                  Ident («namespace».Short (implode (lit "v10")))]],
                          Ident («namespace».Short (implode (lit "v8")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]),
                (Pcon (some («namespace».Short (implode (lit "Cons"))))
                    [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Con (some («namespace».Short (implode (lit "Tupc"))))
                                [App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v2")))]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App ListAppend
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []])
                          (Con (some («namespace».Short (implode (lit "[]")))) [])),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                        ast.If
                          (App Equality
                            [Ident («namespace».Short (implode (lit "v10"))),
                              Con (some («namespace».Short (implode (lit "Tagc"))))
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "fst"))),
                                      Ident («namespace».Short (implode (lit "v1")))],
                                  App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "List"))
                                          («namespace».Short (implode (lit "length")))),
                                      Ident («namespace».Short (implode (lit "v2")))]]])
                          (Con (some («namespace».Short (implode (lit "::"))))
                            [App ListAppend
                                [Ident («namespace».Short (implode (lit "v2"))),
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []])
                          (Con (some («namespace».Short (implode (lit "[]")))) []))]),
                (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v6"))],
                  Con (some («namespace».Short (implode (lit "[]")))) []),
                (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v7"))],
                  ast.If
                    (App Equality
                      [Ident («namespace».Short (implode (lit "v10"))),
                        Con (some («namespace».Short (implode (lit "Refc")))) []])
                    (Con (some («namespace».Short (implode (lit "::"))))
                      [Con (some («namespace».Short (implode (lit "::"))))
                          [Ident («namespace».Short (implode (lit "v7"))),
                            Ident («namespace».Short (implode (lit "v8")))],
                        Con (some («namespace».Short (implode (lit "[]")))) []])
                    (Con (some («namespace».Short (implode (lit "[]")))) []))])]))

/- HOL4: from_cakeProg_env_155 = write «pattern_exh_spec_row» pattern_exh_spec_row_v from_cakeProg_env_154 -/
def from_cakeProg_env_155 : sem_env v :=
  write (implode (lit "pattern_exh_spec_row")) pattern_exh_spec_row_v from_cakeProg_env_154

/- HOL4: pattern_exh_spec_mat_v =
  Recclosure (merge_env from_cakeProg_env_155 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_spec_mat»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v4»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App ListAppend
               [App Opapp [App Opapp [Var (Short «pattern_exh_spec_row»); Var (Short «v3»)]; Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «pattern_exh_spec_mat»); Var (Short «v3»)]; Var (Short «v1»)]])]))]
    «pattern_exh_spec_mat» -/
def pattern_exh_spec_mat_v : v :=
  Recclosure (merge_env from_cakeProg_env_155 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_spec_mat"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App ListAppend
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_spec_row"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_spec_mat"))),
                            Ident («namespace».Short (implode (lit "v3")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "pattern_exh_spec_mat"))

/- HOL4: from_cakeProg_env_156 = write «pattern_exh_spec_mat» pattern_exh_spec_mat_v from_cakeProg_env_155 -/
def from_cakeProg_env_156 : sem_env v :=
  write (implode (lit "pattern_exh_spec_mat")) pattern_exh_spec_mat_v from_cakeProg_env_155

/- HOL4: pattern_exh_spec_mats_v =
  Recclosure (merge_env from_cakeProg_env_156 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_spec_mats»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [App Opapp [App Opapp [Var (Short «pattern_exh_spec_mat»); Var (Short «v2»)]; Var (Short «v4»)];
                App Opapp [App Opapp [Var (Short «pattern_exh_spec_mats»); Var (Short «v1»)]; Var (Short «v4»)]])]))]
    «pattern_exh_spec_mats» -/
def pattern_exh_spec_mats_v : v :=
  Recclosure (merge_env from_cakeProg_env_156 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_spec_mats"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_spec_mat"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_spec_mats"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "pattern_exh_spec_mats"))

/- HOL4: from_cakeProg_env_157 = write «pattern_exh_spec_mats» pattern_exh_spec_mats_v from_cakeProg_env_156 -/
def from_cakeProg_env_157 : sem_env v :=
  write (implode (lit "pattern_exh_spec_mats")) pattern_exh_spec_mats_v from_cakeProg_env_156

/- HOL4: pattern_exh_exh_matrix_v =
  Recclosure (merge_env from_cakeProg_env_157 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_exh_matrix»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v3»)])
            (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
            (Mat
               (App Opapp
                  [Var (Short «pattern_exh_col_ctors»); Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp
                   [Var (Short «pattern_exh_exh_matrix»);
                    App Opapp
                      [Var (Short «pattern_exh_default_mat»);
                       Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 App Opapp
                   [Var (Short «pattern_exh_exh_mats»);
                    App Opapp
                      [App Opapp [Var (Short «pattern_exh_spec_mats»); Var (Short «v1»)];
                       Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]]])]))]);
     («pattern_exh_exh_mats»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «pattern_exh_exh_matrix»); Var (Short «v2»)])
            (App Opapp [Var (Short «pattern_exh_exh_mats»); Var (Short «v1»)]))])] «pattern_exh_exh_matrix» -/
def pattern_exh_exh_matrix_v : v :=
  Recclosure (merge_env from_cakeProg_env_157 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_exh_matrix"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              ast.If
                (App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v3")))])
                (App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])
                (Mat
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_col_ctors"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))]])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_exh_exh_matrix"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "pattern_exh_default_mat"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2")))]]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_exh_exh_mats"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "pattern_exh_spec_mats"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2")))]]])]))]),
      (implode (lit "pattern_exh_exh_mats"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "pattern_exh_exh_matrix"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "pattern_exh_exh_mats"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "pattern_exh_exh_matrix"))

/- HOL4: pattern_exh_exh_mats_v =
  Recclosure (merge_env from_cakeProg_env_157 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_exh_matrix»,«v4»,
      Mat (Var (Short «v4»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v3»; Pvar «v2»],
          If (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v3»)])
            (App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)])
            (Mat
               (App Opapp
                  [Var (Short «pattern_exh_col_ctors»); Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]])
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp
                   [Var (Short «pattern_exh_exh_matrix»);
                    App Opapp
                      [Var (Short «pattern_exh_default_mat»);
                       Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]]]);
                (Pcon (SOME (Short «Some»)) [Pvar «v1»],
                 App Opapp
                   [Var (Short «pattern_exh_exh_mats»);
                    App Opapp
                      [App Opapp [Var (Short «pattern_exh_spec_mats»); Var (Short «v1»)];
                       Con (SOME (Short «::»)) [Var (Short «v3»); Var (Short «v2»)]]])]))]);
     («pattern_exh_exh_mats»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Log Andalso (App Opapp [Var (Short «pattern_exh_exh_matrix»); Var (Short «v2»)])
            (App Opapp [Var (Short «pattern_exh_exh_mats»); Var (Short «v1»)]))])] «pattern_exh_exh_mats» -/
def pattern_exh_exh_mats_v : v :=
  Recclosure (merge_env from_cakeProg_env_157 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_exh_matrix"), implode (lit "v4"),
        Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              ast.If
                (App Opapp
                  [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "null")))),
                    Ident («namespace».Short (implode (lit "v3")))])
                (App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])
                (Mat
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_col_ctors"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Ident («namespace».Short (implode (lit "v3"))),
                          Ident («namespace».Short (implode (lit "v2")))]])
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_exh_exh_matrix"))),
                          App Opapp
                            [Ident («namespace».Short (implode (lit "pattern_exh_default_mat"))),
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2")))]]]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                      App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_exh_exh_mats"))),
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "pattern_exh_spec_mats"))),
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v3"))),
                                  Ident («namespace».Short (implode (lit "v2")))]]])]))]),
      (implode (lit "pattern_exh_exh_mats"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Log Andalso
                (App Opapp
                  [Ident («namespace».Short (implode (lit "pattern_exh_exh_matrix"))),
                    Ident («namespace».Short (implode (lit "v2")))])
                (App Opapp
                  [Ident («namespace».Short (implode (lit "pattern_exh_exh_mats"))),
                    Ident («namespace».Short (implode (lit "v1")))]))])]
    (implode (lit "pattern_exh_exh_mats"))

/- HOL4: from_cakeProg_env_158 =
  write «pattern_exh_exh_matrix» pattern_exh_exh_matrix_v
    (write «pattern_exh_exh_mats» pattern_exh_exh_mats_v from_cakeProg_env_157) -/
def from_cakeProg_env_158 : sem_env v :=
  write (implode (lit "pattern_exh_exh_matrix")) pattern_exh_exh_matrix_v
    (write (implode (lit "pattern_exh_exh_mats")) pattern_exh_exh_mats_v from_cakeProg_env_157)

/- HOL4: pattern_exh_mk_rows_v =
  Recclosure (merge_env from_cakeProg_env_158 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_mk_rows»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [Con (SOME (Short «::»)) [Var (Short «v2»); Con (SOME (Short «[]»)) []];
             App Opapp [Var (Short «pattern_exh_mk_rows»); Var (Short «v1»)]])])] «pattern_exh_mk_rows» -/
def pattern_exh_mk_rows_v : v :=
  Recclosure (merge_env from_cakeProg_env_158 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_mk_rows"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v2"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_mk_rows"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pattern_exh_mk_rows"))

/- HOL4: from_cakeProg_env_159 = write «pattern_exh_mk_rows» pattern_exh_mk_rows_v from_cakeProg_env_158 -/
def from_cakeProg_env_159 : sem_env v :=
  write (implode (lit "pattern_exh_mk_rows")) pattern_exh_mk_rows_v from_cakeProg_env_158

/- HOL4: pattern_exh_mk_conses_v =
  Recclosure (merge_env from_cakeProg_env_159 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_mk_conses»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [Con (SOME (Short «Cons»)) [Var (Short «v4»); Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «pattern_exh_mk_conses»); Var (Short «v4»)]; Var (Short «v1»)]])]))]
    «pattern_exh_mk_conses» -/
def pattern_exh_mk_conses_v : v :=
  Recclosure (merge_env from_cakeProg_env_159 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_mk_conses"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "Cons"))))
                      [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_mk_conses"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "pattern_exh_mk_conses"))

/- HOL4: from_cakeProg_env_160 = write «pattern_exh_mk_conses» pattern_exh_mk_conses_v from_cakeProg_env_159 -/
def from_cakeProg_env_160 : sem_env v :=
  write (implode (lit "pattern_exh_mk_conses")) pattern_exh_mk_conses_v from_cakeProg_env_159

/- HOL4: pattern_exh_mk_refs_v =
  Recclosure (merge_env from_cakeProg_env_160 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_mk_refs»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [Con (SOME (Short «Ref»)) [Var (Short «v2»)];
             App Opapp [Var (Short «pattern_exh_mk_refs»); Var (Short «v1»)]])])] «pattern_exh_mk_refs» -/
def pattern_exh_mk_refs_v : v :=
  Recclosure (merge_env from_cakeProg_env_160 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_mk_refs"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Ref")))) [Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_mk_refs"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pattern_exh_mk_refs"))

/- HOL4: from_cakeProg_env_161 = write «pattern_exh_mk_refs» pattern_exh_mk_refs_v from_cakeProg_env_160 -/
def from_cakeProg_env_161 : sem_env v :=
  write (implode (lit "pattern_exh_mk_refs")) pattern_exh_mk_refs_v from_cakeProg_env_160

/- HOL4: pattern_exh_add_head_v =
  Recclosure (merge_env from_cakeProg_env_161 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_add_head»,«v4»,
      Fun «v3»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             Con (SOME (Short «::»))
               [Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v2»)];
                App Opapp [App Opapp [Var (Short «pattern_exh_add_head»); Var (Short «v4»)]; Var (Short «v1»)]])]))]
    «pattern_exh_add_head» -/
def pattern_exh_add_head_v : v :=
  Recclosure (merge_env from_cakeProg_env_161 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_add_head"), implode (lit "v4"),
        Fun (implode (lit "v3"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                Con (some («namespace».Short (implode (lit "::"))))
                  [Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v4"))), Ident («namespace».Short (implode (lit "v2")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_add_head"))),
                            Ident («namespace».Short (implode (lit "v4")))],
                        Ident («namespace».Short (implode (lit "v1")))]])]))]
    (implode (lit "pattern_exh_add_head"))

/- HOL4: from_cakeProg_env_162 = write «pattern_exh_add_head» pattern_exh_add_head_v from_cakeProg_env_161 -/
def from_cakeProg_env_162 : sem_env v :=
  write (implode (lit "pattern_exh_add_head")) pattern_exh_add_head_v from_cakeProg_env_161

/- HOL4: pattern_exh_mk_prods_v =
  Recclosure (merge_env from_cakeProg_env_162 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_mk_prods»,«v3»,
      Fun «v4»
        (Mat (Var (Short «v3»))
           [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
            (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
             App ListAppend
               [App Opapp [App Opapp [Var (Short «pattern_exh_add_head»); Var (Short «v2»)]; Var (Short «v4»)];
                App Opapp [App Opapp [Var (Short «pattern_exh_mk_prods»); Var (Short «v1»)]; Var (Short «v4»)]])]))]
    «pattern_exh_mk_prods» -/
def pattern_exh_mk_prods_v : v :=
  Recclosure (merge_env from_cakeProg_env_162 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_mk_prods"), implode (lit "v3"),
        Fun (implode (lit "v4"))
          (Mat (Ident («namespace».Short (implode (lit "v3"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con (some («namespace».Short (implode (lit "[]")))) []),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App ListAppend
                  [App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_add_head"))),
                            Ident («namespace».Short (implode (lit "v2")))],
                        Ident («namespace».Short (implode (lit "v4")))],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_mk_prods"))),
                            Ident («namespace».Short (implode (lit "v1")))],
                        Ident («namespace».Short (implode (lit "v4")))]])]))]
    (implode (lit "pattern_exh_mk_prods"))

/- HOL4: from_cakeProg_env_163 = write «pattern_exh_mk_prods» pattern_exh_mk_prods_v from_cakeProg_env_162 -/
def from_cakeProg_env_163 : sem_env v :=
  write (implode (lit "pattern_exh_mk_prods")) pattern_exh_mk_prods_v from_cakeProg_env_162

/- HOL4: pattern_exh_expand_list_v =
  Recclosure (merge_env from_cakeProg_env_163 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_expand»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «Any»)) [],Con (SOME (Short «::»)) [Con (SOME (Short «Any»)) []; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Cons»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp [Var (Short «pattern_exh_mk_conses»); Var (Short «v2»)];
             App Opapp [Var (Short «pattern_exh_expand_list»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Or_1»)) [Pvar «v4»; Pvar «v3»],
          App ListAppend
            [App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v4»)];
             App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v3»)]]);
         (Pcon (SOME (Short «Lit»)) [Pvar «v5»],
          Con (SOME (Short «::»)) [Con (SOME (Short «Lit»)) [Var (Short «v5»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Ref»)) [Pvar «v6»],
          App Opapp [Var (Short «pattern_exh_mk_refs»); App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v6»)]])]);
     («pattern_exh_expand_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp
               [Var (Short «pattern_exh_mk_prods»); App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v2»)]];
             App Opapp [Var (Short «pattern_exh_expand_list»); Var (Short «v1»)]])])] «pattern_exh_expand_list» -/
def pattern_exh_expand_list_v : v :=
  Recclosure (merge_env from_cakeProg_env_163 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_expand"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Any")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "Cons"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_mk_conses"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v5"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Lit")))) [Ident («namespace».Short (implode (lit "v5")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v6"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "pattern_exh_mk_refs"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                      Ident («namespace».Short (implode (lit "v6")))]])]),
      (implode (lit "pattern_exh_expand_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_mk_prods"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                          Ident («namespace».Short (implode (lit "v2")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pattern_exh_expand_list"))

/- HOL4: pattern_exh_expand_v =
  Recclosure (merge_env from_cakeProg_env_163 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_expand»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «Any»)) [],Con (SOME (Short «::»)) [Con (SOME (Short «Any»)) []; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Cons»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp [Var (Short «pattern_exh_mk_conses»); Var (Short «v2»)];
             App Opapp [Var (Short «pattern_exh_expand_list»); Var (Short «v1»)]]);
         (Pcon (SOME (Short «Or_1»)) [Pvar «v4»; Pvar «v3»],
          App ListAppend
            [App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v4»)];
             App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v3»)]]);
         (Pcon (SOME (Short «Lit»)) [Pvar «v5»],
          Con (SOME (Short «::»)) [Con (SOME (Short «Lit»)) [Var (Short «v5»)]; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «Ref»)) [Pvar «v6»],
          App Opapp [Var (Short «pattern_exh_mk_refs»); App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v6»)]])]);
     («pattern_exh_expand_list»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «::»)) [Con (SOME (Short «[]»)) []; Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp
               [Var (Short «pattern_exh_mk_prods»); App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v2»)]];
             App Opapp [Var (Short «pattern_exh_expand_list»); Var (Short «v1»)]])])] «pattern_exh_expand» -/
def pattern_exh_expand_v : v :=
  Recclosure (merge_env from_cakeProg_env_163 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_expand"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Any")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "Cons"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_mk_conses"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v5"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "Lit")))) [Ident («namespace».Short (implode (lit "v5")))],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v6"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "pattern_exh_mk_refs"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                      Ident («namespace».Short (implode (lit "v6")))]])]),
      (implode (lit "pattern_exh_expand_list"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_mk_prods"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                          Ident («namespace».Short (implode (lit "v2")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_exh_expand_list"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pattern_exh_expand"))

/- HOL4: from_cakeProg_env_164 =
  write «pattern_exh_expand» pattern_exh_expand_v
    (write «pattern_exh_expand_list» pattern_exh_expand_list_v from_cakeProg_env_163) -/
def from_cakeProg_env_164 : sem_env v :=
  write (implode (lit "pattern_exh_expand")) pattern_exh_expand_v
    (write (implode (lit "pattern_exh_expand_list")) pattern_exh_expand_list_v from_cakeProg_env_163)

/- HOL4: pattern_exh_or_rows_v =
  Recclosure (merge_env from_cakeProg_env_164 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_exh_or_rows»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              App ListAppend
                [App Opapp
                   [Var (Short «pattern_exh_mk_rows»); App Opapp [Var (Short «pattern_exh_expand»); Var (Short «v2»)]];
                 App Opapp [Var (Short «pattern_exh_or_rows»); Var (Short «v3»)]])])])] «pattern_exh_or_rows» -/
def pattern_exh_or_rows_v : v :=
  Recclosure (merge_env from_cakeProg_env_164 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_exh_or_rows"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App ListAppend
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_mk_rows"))),
                            App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_exh_expand"))),
                                Ident («namespace».Short (implode (lit "v2")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_exh_or_rows"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "pattern_exh_or_rows"))

/- HOL4: from_cakeProg_env_165 = write «pattern_exh_or_rows» pattern_exh_or_rows_v from_cakeProg_env_164 -/
def from_cakeProg_env_165 : sem_env v :=
  write (implode (lit "pattern_exh_or_rows")) pattern_exh_or_rows_v from_cakeProg_env_164

/- HOL4: pattern_exh_exh_rows_v =
  Closure (merge_env from_cakeProg_env_165 (merge_env from_flatProg_env_54 init_env)) «v1»
    (App Opapp [Var (Short «pattern_exh_exh_matrix»); App Opapp [Var (Short «pattern_exh_or_rows»); Var (Short «v1»)]]) -/
def pattern_exh_exh_rows_v : v :=
  Closure (merge_env from_cakeProg_env_165 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "pattern_exh_exh_matrix"))),
        App Opapp
          [Ident («namespace».Short (implode (lit "pattern_exh_or_rows"))),
            Ident («namespace».Short (implode (lit "v1")))]])

/- HOL4: from_cakeProg_env_166 = write «pattern_exh_exh_rows» pattern_exh_exh_rows_v from_cakeProg_env_165 -/
def from_cakeProg_env_166 : sem_env v :=
  write (implode (lit "pattern_exh_exh_rows")) pattern_exh_exh_rows_v from_cakeProg_env_165

/- HOL4: pattern_comp_insert_any_v =
  Recclosure (merge_env from_cakeProg_env_166 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_comp_insert_any»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v5»))
            [(Pcon (SOME (Short «[]»)) [],
              Mat (Var (Short «v6»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con NONE [Con (SOME (Short «Any»)) []; Var (Short «v1»)]; Con (SOME (Short «[]»)) []])]);
             (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
              Con (SOME (Short «::»))
                [Var (Short «v6»);
                 App Opapp
                   [Var (Short «pattern_comp_insert_any»); Con (SOME (Short «::»)) [Var (Short «v4»); Var (Short «v3»)]]])])])]
    «pattern_comp_insert_any» -/
def pattern_comp_insert_any_v : v :=
  Recclosure (merge_env from_cakeProg_env_166 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_comp_insert_any"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              Mat (Ident («namespace».Short (implode (lit "v5"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Mat (Ident («namespace».Short (implode (lit "v6"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [Con none
                                [Con (some («namespace».Short (implode (lit "Any")))) [],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              Con (some («namespace».Short (implode (lit "[]")))) []])]),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Con (some («namespace».Short (implode (lit "::"))))
                      [Ident («namespace».Short (implode (lit "v6"))),
                        App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_comp_insert_any"))),
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Ident («namespace».Short (implode (lit "v4"))),
                                Ident («namespace».Short (implode (lit "v3")))]]])])])]
    (implode (lit "pattern_comp_insert_any"))

/- HOL4: from_cakeProg_env_167 = write «pattern_comp_insert_any» pattern_comp_insert_any_v from_cakeProg_env_166 -/
def from_cakeProg_env_167 : sem_env v :=
  write (implode (lit "pattern_comp_insert_any")) pattern_comp_insert_any_v from_cakeProg_env_166

/- HOL4: pattern_comp_mk_if_v =
  Closure (merge_env from_cakeProg_env_167 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (Fun «v3»
          (If (App Opapp [Var (Short «pattern_comp_is_true»); Var (Short «v1»)]) (Var (Short «v2»))
             (Con (SOME (Short «If»)) [Var (Short «v1»); Var (Short «v2»); Var (Short «v3»)])))) -/
def pattern_comp_mk_if_v : v :=
  Closure (merge_env from_cakeProg_env_167 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Fun (implode (lit "v3"))
        (ast.If
          (App Opapp
            [Ident («namespace».Short (implode (lit "pattern_comp_is_true"))),
              Ident («namespace».Short (implode (lit "v1")))])
          (Ident («namespace».Short (implode (lit "v2"))))
          (Con (some («namespace».Short (implode (lit "If"))))
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2"))),
              Ident («namespace».Short (implode (lit "v3")))]))))

/- HOL4: from_cakeProg_env_168 = write «pattern_comp_mk_if» pattern_comp_mk_if_v from_cakeProg_env_167 -/
def from_cakeProg_env_168 : sem_env v :=
  write (implode (lit "pattern_comp_mk_if")) pattern_comp_mk_if_v from_cakeProg_env_167

/- HOL4: pattern_comp_mk_conj_v =
  Closure (merge_env from_cakeProg_env_168 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (If (App Opapp [Var (Short «pattern_comp_is_true»); Var (Short «v1»)]) (Var (Short «v2»))
          (If (App Opapp [Var (Short «pattern_comp_is_true»); Var (Short «v2»)]) (Var (Short «v1»))
             (Con (SOME (Short «Conj»)) [Var (Short «v1»); Var (Short «v2»)])))) -/
def pattern_comp_mk_conj_v : v :=
  Closure (merge_env from_cakeProg_env_168 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If
        (App Opapp
          [Ident («namespace».Short (implode (lit "pattern_comp_is_true"))),
            Ident («namespace».Short (implode (lit "v1")))])
        (Ident («namespace».Short (implode (lit "v2"))))
        (ast.If
          (App Opapp
            [Ident («namespace».Short (implode (lit "pattern_comp_is_true"))),
              Ident («namespace».Short (implode (lit "v2")))])
          (Ident («namespace».Short (implode (lit "v1"))))
          (Con (some («namespace».Short (implode (lit "Conj"))))
            [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))]))))

/- HOL4: from_cakeProg_env_169 = write «pattern_comp_mk_conj» pattern_comp_mk_conj_v from_cakeProg_env_168 -/
def from_cakeProg_env_169 : sem_env v :=
  write (implode (lit "pattern_comp_mk_conj")) pattern_comp_mk_conj_v from_cakeProg_env_168

/- HOL4: pattern_comp_get_pos_v =
  Recclosure (merge_env from_cakeProg_env_169 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_comp_get_pos»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Emptypos»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Pos»)) [Var (Short «v2»); App Opapp [Var (Short «pattern_comp_get_pos»); Var (Short «v1»)]])])]
    «pattern_comp_get_pos» -/
def pattern_comp_get_pos_v : v :=
  Recclosure (merge_env from_cakeProg_env_169 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_comp_get_pos"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Emptypos")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Pos"))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "pattern_comp_get_pos"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "pattern_comp_get_pos"))

/- HOL4: from_cakeProg_env_170 = write «pattern_comp_get_pos» pattern_comp_get_pos_v from_cakeProg_env_169 -/
def from_cakeProg_env_170 : sem_env v :=
  write (implode (lit "pattern_comp_get_pos")) pattern_comp_get_pos_v from_cakeProg_env_169

/- HOL4: pattern_comp_mk_disj_v =
  Closure (merge_env from_cakeProg_env_170 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (If
          (Log Orelse (App Opapp [Var (Short «pattern_comp_is_true»); Var (Short «v1»)])
             (App Opapp [Var (Short «pattern_comp_is_true»); Var (Short «v2»)])) (Con (SOME (Short «True_1»)) [])
          (Con (SOME (Short «Disj»)) [Var (Short «v1»); Var (Short «v2»)]))) -/
def pattern_comp_mk_disj_v : v :=
  Closure (merge_env from_cakeProg_env_170 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (ast.If
        (Log Orelse
          (App Opapp
            [Ident («namespace».Short (implode (lit "pattern_comp_is_true"))),
              Ident («namespace».Short (implode (lit "v1")))])
          (App Opapp
            [Ident («namespace».Short (implode (lit "pattern_comp_is_true"))),
              Ident («namespace».Short (implode (lit "v2")))]))
        (Con (some («namespace».Short (implode (lit "True_1")))) [])
        (Con (some («namespace».Short (implode (lit "Disj"))))
          [Ident («namespace».Short (implode (lit "v1"))), Ident («namespace».Short (implode (lit "v2")))])))

/- HOL4: from_cakeProg_env_171 = write «pattern_comp_mk_disj» pattern_comp_mk_disj_v from_cakeProg_env_170 -/
def from_cakeProg_env_171 : sem_env v :=
  write (implode (lit "pattern_comp_mk_disj")) pattern_comp_mk_disj_v from_cakeProg_env_170

/- HOL4: pattern_comp_pat_to_guard_v =
  Recclosure (merge_env from_cakeProg_env_171 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_comp_pat_to_guard»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Short «Any»)) [],Con (SOME (Short «True_1»)) []);
            (Pcon (SOME (Short «Cons»)) [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «pattern_comp_pats_to_guard»); Var (Short «v10»)]; Lit (IntLit 0)];
                    Var (Short «v4»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App Opapp
                       [App Opapp
                          [Var (Short «pattern_comp_mk_conj»);
                           Con (SOME (Short «Postest»))
                             [App Opapp
                                [Var (Short «pattern_comp_get_pos»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v10»)]];
                              Con (SOME (Short «Tagleneq»))
                                [Var (Short «v2»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]]]];
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «pattern_comp_pats_to_guard»); Var (Short «v10»)]; Lit (IntLit 0)];
                           Var (Short «v4»)]])])]);
            (Pcon (SOME (Short «Or_1»)) [Pvar «v7»; Pvar «v6»],
             App Opapp
               [App Opapp
                  [Var (Short «pattern_comp_mk_disj»);
                   App Opapp [App Opapp [Var (Short «pattern_comp_pat_to_guard»); Var (Short «v10»)]; Var (Short «v7»)]];
                App Opapp [App Opapp [Var (Short «pattern_comp_pat_to_guard»); Var (Short «v10»)]; Var (Short «v6»)]]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v8»],
             Con (SOME (Short «Postest»))
               [App Opapp
                  [Var (Short «pattern_comp_get_pos»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v10»)]];
                Con (SOME (Short «Liteq»)) [Var (Short «v8»)]]);
            (Pcon (SOME (Short «Ref»)) [Pvar «v9»],
             App Opapp
               [App Opapp
                  [Var (Short «pattern_comp_pat_to_guard»); Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v10»)]];
                Var (Short «v9»)])]));
     («pattern_comp_pats_to_guard»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «True_1»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «[]»)) [],
                    App Opapp
                      [App Opapp
                         [Var (Short «pattern_comp_pat_to_guard»);
                          Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]]; Var (Short «v4»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [Var (Short «pattern_comp_mk_conj»);
                          App Opapp
                            [App Opapp
                               [Var (Short «pattern_comp_pat_to_guard»);
                                Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]]; Var (Short «v4»)]];
                       App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «pattern_comp_pats_to_guard»); Var (Short «v5»)];
                             App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])))]
    «pattern_comp_pat_to_guard» -/
def pattern_comp_pat_to_guard_v : v :=
  Recclosure (merge_env from_cakeProg_env_171 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_comp_pat_to_guard"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
                Con (some («namespace».Short (implode (lit "True_1")))) []),
              (Pcon (some («namespace».Short (implode (lit "Cons"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_guard"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              ast.Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v4")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "pattern_comp_mk_conj"))),
                                    Con (some («namespace».Short (implode (lit "Postest"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "pattern_comp_get_pos"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "rev")))),
                                                Ident («namespace».Short (implode (lit "v10")))]],
                                        Con (some («namespace».Short (implode (lit "Tagleneq"))))
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v4")))]]]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_guard"))),
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        ast.Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v4")))]])])]),
              (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_comp_mk_disj"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Ident («namespace».Short (implode (lit "v7")))]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v6")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Postest"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_comp_get_pos"))),
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            Ident («namespace».Short (implode (lit "v10")))]],
                    Con (some («namespace».Short (implode (lit "Liteq"))))
                      [Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v9"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v10")))]],
                    Ident («namespace».Short (implode (lit "v9")))])])),
      (implode (lit "pattern_comp_pats_to_guard"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "True_1")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    Ident («namespace».Short (implode (lit "v5")))]],
                            Ident («namespace».Short (implode (lit "v4")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_comp_mk_conj"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Ident («namespace».Short (implode (lit "v5")))]],
                                    Ident («namespace».Short (implode (lit "v4")))]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_guard"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        ast.Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]])])])))]
    (implode (lit "pattern_comp_pat_to_guard"))

/- HOL4: pattern_comp_pats_to_guard_v =
  Recclosure (merge_env from_cakeProg_env_171 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_comp_pat_to_guard»,«v10»,
      Fun «v11»
        (Mat (Var (Short «v11»))
           [(Pcon (SOME (Short «Any»)) [],Con (SOME (Short «True_1»)) []);
            (Pcon (SOME (Short «Cons»)) [Pvar «v5»; Pvar «v4»],
             Mat (Var (Short «v5»))
               [(Pcon (SOME (Short «None»)) [],
                 App Opapp
                   [App Opapp [App Opapp [Var (Short «pattern_comp_pats_to_guard»); Var (Short «v10»)]; Lit (IntLit 0)];
                    Var (Short «v4»)]);
                (Pcon (SOME (Short «Some»)) [Pvar «v3»],
                 Mat (Var (Short «v3»))
                   [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                     App Opapp
                       [App Opapp
                          [Var (Short «pattern_comp_mk_conj»);
                           Con (SOME (Short «Postest»))
                             [App Opapp
                                [Var (Short «pattern_comp_get_pos»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v10»)]];
                              Con (SOME (Short «Tagleneq»))
                                [Var (Short «v2»); App Opapp [Var (Long «List» (Short «length»)); Var (Short «v4»)]]]];
                        App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «pattern_comp_pats_to_guard»); Var (Short «v10»)]; Lit (IntLit 0)];
                           Var (Short «v4»)]])])]);
            (Pcon (SOME (Short «Or_1»)) [Pvar «v7»; Pvar «v6»],
             App Opapp
               [App Opapp
                  [Var (Short «pattern_comp_mk_disj»);
                   App Opapp [App Opapp [Var (Short «pattern_comp_pat_to_guard»); Var (Short «v10»)]; Var (Short «v7»)]];
                App Opapp [App Opapp [Var (Short «pattern_comp_pat_to_guard»); Var (Short «v10»)]; Var (Short «v6»)]]);
            (Pcon (SOME (Short «Lit»)) [Pvar «v8»],
             Con (SOME (Short «Postest»))
               [App Opapp
                  [Var (Short «pattern_comp_get_pos»); App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v10»)]];
                Con (SOME (Short «Liteq»)) [Var (Short «v8»)]]);
            (Pcon (SOME (Short «Ref»)) [Pvar «v9»],
             App Opapp
               [App Opapp
                  [Var (Short «pattern_comp_pat_to_guard»); Con (SOME (Short «::»)) [Lit (IntLit 0); Var (Short «v10»)]];
                Var (Short «v9»)])]));
     («pattern_comp_pats_to_guard»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Mat (Var (Short «v7»))
              [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «True_1»)) []);
               (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                Mat (Var (Short «v3»))
                  [(Pcon (SOME (Short «[]»)) [],
                    App Opapp
                      [App Opapp
                         [Var (Short «pattern_comp_pat_to_guard»);
                          Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]]; Var (Short «v4»)]);
                   (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
                    App Opapp
                      [App Opapp
                         [Var (Short «pattern_comp_mk_conj»);
                          App Opapp
                            [App Opapp
                               [Var (Short «pattern_comp_pat_to_guard»);
                                Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v5»)]]; Var (Short «v4»)]];
                       App Opapp
                         [App Opapp
                            [App Opapp [Var (Short «pattern_comp_pats_to_guard»); Var (Short «v5»)];
                             App (Arith Add IntT) [Var (Short «v6»); Lit (IntLit 1)]];
                          Con (SOME (Short «::»)) [Var (Short «v2»); Var (Short «v1»)]]])])])))]
    «pattern_comp_pats_to_guard» -/
def pattern_comp_pats_to_guard_v : v :=
  Recclosure (merge_env from_cakeProg_env_171 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_comp_pat_to_guard"), implode (lit "v10"),
        Fun (implode (lit "v11"))
          (Mat (Ident («namespace».Short (implode (lit "v11"))))
            [(Pcon (some («namespace».Short (implode (lit "Any")))) [],
                Con (some («namespace».Short (implode (lit "True_1")))) []),
              (Pcon (some («namespace».Short (implode (lit "Cons"))))
                  [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                Mat (Ident («namespace».Short (implode (lit "v5"))))
                  [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_guard"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              ast.Lit (IntLit (int_of_num 0))],
                          Ident («namespace».Short (implode (lit "v4")))]),
                    (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v3"))],
                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "pattern_comp_mk_conj"))),
                                    Con (some («namespace».Short (implode (lit "Postest"))))
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "pattern_comp_get_pos"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "rev")))),
                                                Ident («namespace».Short (implode (lit "v10")))]],
                                        Con (some («namespace».Short (implode (lit "Tagleneq"))))
                                          [Ident («namespace».Short (implode (lit "v2"))),
                                            App Opapp
                                              [Ident
                                                  («namespace».Long (implode (lit "List"))
                                                    («namespace».Short (implode (lit "length")))),
                                                Ident («namespace».Short (implode (lit "v4")))]]]],
                                App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_guard"))),
                                            Ident («namespace».Short (implode (lit "v10")))],
                                        ast.Lit (IntLit (int_of_num 0))],
                                    Ident («namespace».Short (implode (lit "v4")))]])])]),
              (Pcon (some («namespace».Short (implode (lit "Or_1"))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_comp_mk_disj"))),
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                                Ident («namespace».Short (implode (lit "v10")))],
                            Ident («namespace».Short (implode (lit "v7")))]],
                    App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                            Ident («namespace».Short (implode (lit "v10")))],
                        Ident («namespace».Short (implode (lit "v6")))]]),
              (Pcon (some («namespace».Short (implode (lit "Lit")))) [Pvar (implode (lit "v8"))],
                Con (some («namespace».Short (implode (lit "Postest"))))
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_comp_get_pos"))),
                        App Opapp
                          [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                            Ident («namespace».Short (implode (lit "v10")))]],
                    Con (some («namespace».Short (implode (lit "Liteq"))))
                      [Ident («namespace».Short (implode (lit "v8")))]]),
              (Pcon (some («namespace».Short (implode (lit "Ref")))) [Pvar (implode (lit "v9"))],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                        Con (some («namespace».Short (implode (lit "::"))))
                          [ast.Lit (IntLit (int_of_num 0)), Ident («namespace».Short (implode (lit "v10")))]],
                    Ident («namespace».Short (implode (lit "v9")))])])),
      (implode (lit "pattern_comp_pats_to_guard"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Mat (Ident («namespace».Short (implode (lit "v7"))))
              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                  Con (some («namespace».Short (implode (lit "True_1")))) []),
                (Pcon (some («namespace».Short (implode (lit "::"))))
                    [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                  Mat (Ident («namespace».Short (implode (lit "v3"))))
                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v6"))),
                                    Ident («namespace».Short (implode (lit "v5")))]],
                            Ident («namespace».Short (implode (lit "v4")))]),
                      (Pcon (some («namespace».Short (implode (lit "::"))))
                          [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                        App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_comp_mk_conj"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                                        Con (some («namespace».Short (implode (lit "::"))))
                                          [Ident («namespace».Short (implode (lit "v6"))),
                                            Ident («namespace».Short (implode (lit "v5")))]],
                                    Ident («namespace».Short (implode (lit "v4")))]],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_guard"))),
                                        Ident («namespace».Short (implode (lit "v5")))],
                                    App (Arith ast.Add IntT)
                                      [Ident («namespace».Short (implode (lit "v6"))),
                                        ast.Lit (IntLit (int_of_num 1))]],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Ident («namespace».Short (implode (lit "v1")))]]])])])))]
    (implode (lit "pattern_comp_pats_to_guard"))

/- HOL4: from_cakeProg_env_172 =
  write «pattern_comp_pat_to_guard» pattern_comp_pat_to_guard_v
    (write «pattern_comp_pats_to_guard» pattern_comp_pats_to_guard_v from_cakeProg_env_171) -/
def from_cakeProg_env_172 : sem_env v :=
  write (implode (lit "pattern_comp_pat_to_guard")) pattern_comp_pat_to_guard_v
    (write (implode (lit "pattern_comp_pats_to_guard")) pattern_comp_pats_to_guard_v from_cakeProg_env_171)

/- HOL4: pattern_comp_pats_to_code_v =
  Recclosure (merge_env from_cakeProg_env_172 (merge_env from_flatProg_env_54 init_env))
    [(«pattern_comp_pats_to_code»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Fail_2»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              App Opapp
                [App Opapp
                   [App Opapp
                      [Var (Short «pattern_comp_mk_if»);
                       App Opapp
                         [App Opapp [Var (Short «pattern_comp_pat_to_guard»); Con (SOME (Short «[]»)) []];
                          Var (Short «v2»)]]; Con (SOME (Short «Leaf»)) [Var (Short «v1»)]];
                 App Opapp [Var (Short «pattern_comp_pats_to_code»); Var (Short «v3»)]])])])]
    «pattern_comp_pats_to_code» -/
def pattern_comp_pats_to_code_v : v :=
  Recclosure (merge_env from_cakeProg_env_172 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "pattern_comp_pats_to_code"), implode (lit "v5"),
        Mat (Ident («namespace».Short (implode (lit "v5"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "Fail_2")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "pattern_comp_mk_if"))),
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "pattern_comp_pat_to_guard"))),
                                        Con (some («namespace».Short (implode (lit "[]")))) []],
                                    Ident («namespace».Short (implode (lit "v2")))]],
                            Con (some («namespace».Short (implode (lit "Leaf"))))
                              [Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_code"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])])]
    (implode (lit "pattern_comp_pats_to_code"))

/- HOL4: from_cakeProg_env_173 = write «pattern_comp_pats_to_code» pattern_comp_pats_to_code_v from_cakeProg_env_172 -/
def from_cakeProg_env_173 : sem_env v :=
  write (implode (lit "pattern_comp_pats_to_code")) pattern_comp_pats_to_code_v from_cakeProg_env_172

/- HOL4: pattern_comp_comp_v =
  Closure (merge_env from_cakeProg_env_173 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Let (SOME «v2») (App Opapp [Var (Short «pattern_comp_move_const_up»); Var (Short «v3»)])
       (Let (SOME «v1»)
          (If (App Opapp [Var (Short «pattern_exh_exh_rows»); Var (Short «v2»)])
             (App Opapp [Var (Short «pattern_comp_insert_any»); Var (Short «v2»)]) (Var (Short «v2»)))
          (App Opapp [Var (Short «pattern_comp_pats_to_code»); Var (Short «v1»)]))) -/
def pattern_comp_comp_v : v :=
  Closure (merge_env from_cakeProg_env_173 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Let (some (implode (lit "v2")))
      (App Opapp
        [Ident («namespace».Short (implode (lit "pattern_comp_move_const_up"))),
          Ident («namespace».Short (implode (lit "v3")))])
      (Let (some (implode (lit "v1")))
        (ast.If
          (App Opapp
            [Ident («namespace».Short (implode (lit "pattern_exh_exh_rows"))),
              Ident («namespace».Short (implode (lit "v2")))])
          (App Opapp
            [Ident («namespace».Short (implode (lit "pattern_comp_insert_any"))),
              Ident («namespace».Short (implode (lit "v2")))])
          (Ident («namespace».Short (implode (lit "v2")))))
        (App Opapp
          [Ident («namespace».Short (implode (lit "pattern_comp_pats_to_code"))),
            Ident («namespace».Short (implode (lit "v1")))])))

/- HOL4: from_cakeProg_env_174 = write «pattern_comp_comp» pattern_comp_comp_v from_cakeProg_env_173 -/
def from_cakeProg_env_174 : sem_env v :=
  write (implode (lit "pattern_comp_comp")) pattern_comp_comp_v from_cakeProg_env_173

/- HOL4: flat_pattern_enc_num_to_name_aux_v =
  Recclosure (merge_env from_cakeProg_env_174 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_enc_num_to_name_aux»,«v1»,
      Fun «v2»
        (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); Lit (IntLit 90)])
           (Con (SOME (Short «::»))
              [Lit (Char #".");
               Con (SOME (Short «::»))
                 [Lit (Char #".");
                  Con (SOME (Short «::»))
                    [App (FromTo IntT CharT) [App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 35)]];
                     Var (Short «v2»)]]])
           (App Opapp
              [App Opapp
                 [Var (Short «flat_pattern_enc_num_to_name_aux»);
                  App (Arith Sub IntT) [Var (Short «v1»); Lit (IntLit 90)]];
               Con (SOME (Short «::»)) [Lit (Char #"}"); Var (Short «v2»)]])))] «flat_pattern_enc_num_to_name_aux» -/
def flat_pattern_enc_num_to_name_aux_v : v :=
  Recclosure (merge_env from_cakeProg_env_174 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_enc_num_to_name_aux"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (ast.If
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 90))])
            (Con (some («namespace».Short (implode (lit "::"))))
              [ast.Lit (ast.Char (CHR 46)),
                Con (some («namespace».Short (implode (lit "::"))))
                  [ast.Lit (ast.Char (CHR 46)),
                    Con (some («namespace».Short (implode (lit "::"))))
                      [App (FromTo IntT CharT)
                          [App (Arith ast.Add IntT)
                              [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 35))]],
                        Ident («namespace».Short (implode (lit "v2")))]]])
            (App Opapp
              [App Opapp
                  [Ident («namespace».Short (implode (lit "flat_pattern_enc_num_to_name_aux"))),
                    App (Arith ast.Sub IntT)
                      [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 90))]],
                Con (some («namespace».Short (implode (lit "::"))))
                  [ast.Lit (ast.Char (CHR 125)), Ident («namespace».Short (implode (lit "v2")))]])))]
    (implode (lit "flat_pattern_enc_num_to_name_aux"))

/- HOL4: from_cakeProg_env_175 =
  write «flat_pattern_enc_num_to_name_aux» flat_pattern_enc_num_to_name_aux_v from_cakeProg_env_174 -/
def from_cakeProg_env_175 : sem_env v :=
  write (implode (lit "flat_pattern_enc_num_to_name_aux")) flat_pattern_enc_num_to_name_aux_v from_cakeProg_env_174

/- HOL4: flat_pattern_enc_num_to_name_v =
  Closure (merge_env from_cakeProg_env_175 (merge_env from_flatProg_env_54 init_env)) «v1»
    (App Implode
       [App Opapp
          [App Opapp [Var (Short «flat_pattern_enc_num_to_name_aux»); Var (Short «v1»)]; Con (SOME (Short «[]»)) []]]) -/
def flat_pattern_enc_num_to_name_v : v :=
  Closure (merge_env from_cakeProg_env_175 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (App Implode
      [App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "flat_pattern_enc_num_to_name_aux"))),
                Ident («namespace».Short (implode (lit "v1")))],
            Con (some («namespace».Short (implode (lit "[]")))) []]])

/- HOL4: from_cakeProg_env_176 =
  write «flat_pattern_enc_num_to_name» flat_pattern_enc_num_to_name_v from_cakeProg_env_175 -/
def from_cakeProg_env_176 : sem_env v :=
  write (implode (lit "flat_pattern_enc_num_to_name")) flat_pattern_enc_num_to_name_v from_cakeProg_env_175

/- HOL4: flat_pattern_sum_string_ords_v =
  Recclosure (merge_env from_cakeProg_env_176 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_sum_string_ords»,«v1»,
      Fun «v2»
        (If (App (Test (Compare Lt) IntT) [Var (Short «v1»); App Strlen [Var (Short «v2»)]])
           (App (Arith Add IntT)
              [Let (SOME «k»)
                 (App (Arith Sub IntT)
                    [App (FromTo CharT IntT) [App Strsub [Var (Short «v2»); Var (Short «v1»)]]; Lit (IntLit 35)])
                 (If (App (Test (Compare Lt) IntT) [Var (Short «k»); Lit (IntLit 0)]) (Lit (IntLit 0)) (Var (Short «k»)));
               App Opapp
                 [App Opapp
                    [Var (Short «flat_pattern_sum_string_ords»);
                     App (Arith Add IntT) [Var (Short «v1»); Lit (IntLit 1)]]; Var (Short «v2»)]]) (Lit (IntLit 0))))]
    «flat_pattern_sum_string_ords» -/
def flat_pattern_sum_string_ords_v : v :=
  Recclosure (merge_env from_cakeProg_env_176 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_sum_string_ords"), implode (lit "v1"),
        Fun (implode (lit "v2"))
          (ast.If
            (App (Test (Compare Lt) IntT)
              [Ident («namespace».Short (implode (lit "v1"))),
                App Strlen [Ident («namespace».Short (implode (lit "v2")))]])
            (App (Arith ast.Add IntT)
              [Let (some (implode (lit "k")))
                  (App (Arith ast.Sub IntT)
                    [App (FromTo CharT IntT)
                        [App Strsub
                            [Ident («namespace».Short (implode (lit "v2"))),
                              Ident («namespace».Short (implode (lit "v1")))]],
                      ast.Lit (IntLit (int_of_num 35))])
                  (ast.If
                    (App (Test (Compare Lt) IntT)
                      [Ident («namespace».Short (implode (lit "k"))), ast.Lit (IntLit (int_of_num 0))])
                    (ast.Lit (IntLit (int_of_num 0))) (Ident («namespace».Short (implode (lit "k"))))),
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "flat_pattern_sum_string_ords"))),
                        App (Arith ast.Add IntT)
                          [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 1))]],
                    Ident («namespace».Short (implode (lit "v2")))]])
            (ast.Lit (IntLit (int_of_num 0)))))]
    (implode (lit "flat_pattern_sum_string_ords"))

/- HOL4: from_cakeProg_env_177 =
  write «flat_pattern_sum_string_ords» flat_pattern_sum_string_ords_v from_cakeProg_env_176 -/
def from_cakeProg_env_177 : sem_env v :=
  write (implode (lit "flat_pattern_sum_string_ords")) flat_pattern_sum_string_ords_v from_cakeProg_env_176

/- HOL4: flat_pattern_dec_name_to_num_v =
  Closure (merge_env from_cakeProg_env_177 (merge_env from_flatProg_env_54 init_env)) «v1»
    (If (App (Test (Compare Lt) IntT) [App Strlen [Var (Short «v1»)]; Lit (IntLit 2)]) (Lit (IntLit 0))
       (If
          (Log Andalso (App (Test Equal CharT) [App Strsub [Var (Short «v1»); Lit (IntLit 0)]; Lit (Char #".")])
             (App (Test Equal CharT) [App Strsub [Var (Short «v1»); Lit (IntLit 1)]; Lit (Char #".")]))
          (App Opapp [App Opapp [Var (Short «flat_pattern_sum_string_ords»); Lit (IntLit 2)]; Var (Short «v1»)])
          (Lit (IntLit 0)))) -/
def flat_pattern_dec_name_to_num_v : v :=
  Closure (merge_env from_cakeProg_env_177 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (ast.If
      (App (Test (Compare Lt) IntT)
        [App Strlen [Ident («namespace».Short (implode (lit "v1")))], ast.Lit (IntLit (int_of_num 2))])
      (ast.Lit (IntLit (int_of_num 0)))
      (ast.If
        (Log Andalso
          (App (Test ast.Equal CharT)
            [App Strsub [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 0))],
              ast.Lit (ast.Char (CHR 46))])
          (App (Test ast.Equal CharT)
            [App Strsub [Ident («namespace».Short (implode (lit "v1"))), ast.Lit (IntLit (int_of_num 1))],
              ast.Lit (ast.Char (CHR 46))]))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "flat_pattern_sum_string_ords"))),
                ast.Lit (IntLit (int_of_num 2))],
            Ident («namespace».Short (implode (lit "v1")))])
        (ast.Lit (IntLit (int_of_num 0)))))

/- HOL4: from_cakeProg_env_178 =
  write «flat_pattern_dec_name_to_num» flat_pattern_dec_name_to_num_v from_cakeProg_env_177 -/
def from_cakeProg_env_178 : sem_env v :=
  write (implode (lit "flat_pattern_dec_name_to_num")) flat_pattern_dec_name_to_num_v from_cakeProg_env_177

/- HOL4: flat_pattern_compile_pat_bindings_v =
  Recclosure (merge_env from_cakeProg_env_178 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_compile_pat_bindings»,«v53»,
      Fun «v54»
        (Fun «v55»
           (Fun «v56»
              (Mat (Con NONE [Var (Short «v54»); Var (Short «v55»)])
                 [(Pcon NONE [Pvar «v52»; Pvar «v51»],
                   Mat (Var (Short «v51»))
                     [(Pcon (SOME (Short «[]»)) [],Con NONE [Con (SOME (Short «Ln»)) []; Var (Short «v56»)]);
                      (Pcon (SOME (Short «::»)) [Pvar «v50»; Pvar «v49»],
                       Mat (Var (Short «v50»))
                         [(Pcon NONE [Pvar «v48»; Pvar «v47»],
                           Mat (Var (Short «v47»))
                             [(Pcon NONE [Pvar «v46»; Pvar «v45»],
                               Mat (Var (Short «v48»))
                                 [(Pcon (SOME (Long «explorerProg» (Short «Pany»))) [],
                                   App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «flat_pattern_compile_pat_bindings»); Var (Short «v53»)];
                                            Var (Short «v52»)]; Var (Short «v49»)]; Var (Short «v56»)]);
                                  (Pcon (SOME (Long «explorerProg» (Short «Pvar»))) [Pvar «v4»],
                                   Let (SOME «v3»)
                                     (App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [Var (Short «flat_pattern_compile_pat_bindings»); Var (Short «v53»)];
                                               Var (Short «v52»)]; Var (Short «v49»)]; Var (Short «v56»)])
                                     (Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [App Opapp
                                               [App Opapp
                                                  [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v46»)];
                                                   Con NONE []]; Var (Short «v2»)];
                                             Con (SOME (Long «explorerProg» (Short «Let»)))
                                               [Var (Short «v53»); Con (SOME (Short «Some»)) [Var (Short «v4»)];
                                                Var (Short «v45»); Var (Short «v1»)]])]));
                                  (Pcon (SOME (Long «explorerProg» (Short «Plit»))) [Pvar «v5»],
                                   App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [Var (Short «flat_pattern_compile_pat_bindings»); Var (Short «v53»)];
                                            Var (Short «v52»)]; Var (Short «v49»)]; Var (Short «v56»)]);
                                  (Pcon (SOME (Long «explorerProg» (Short «Pcon»))) [Pvar «v33»; Pvar «v32»],
                                   Let (SOME «v26»)
                                     (App Opapp
                                        [App Opapp
                                           [Var (Long «List» (Short «map»));
                                            Fun «v31»
                                              (Mat (Var (Short «v31»))
                                                 [(Pcon NONE [Pvar «v30»; Pvar «v29»],
                                                   Let (SOME «v28»)
                                                     (App (Arith Add IntT)
                                                        [App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 1)];
                                                         Var (Short «v30»)])
                                                     (Let (SOME «v27»)
                                                        (App Opapp
                                                           [Var (Short «flat_pattern_enc_num_to_name»);
                                                            Var (Short «v28»)])
                                                        (Con NONE
                                                           [Con NONE [Var (Short «v30»); Var (Short «v27»)];
                                                            Con NONE
                                                              [Var (Short «v29»);
                                                               Con NONE
                                                                 [Var (Short «v28»);
                                                                  Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                                                    [Var (Short «v53»); Var (Short «v27»)]]]])))])];
                                         App Opapp
                                           [App Opapp
                                              [Var (Long «from_bvlProg» (Short «misc_enumerate»)); Lit (IntLit 0)];
                                            Var (Short «v32»)]])
                                     (Let (SOME «v25»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «flat_pattern_compile_pat_bindings»); Var (Short «v53»)];
                                                  App (Arith Add IntT)
                                                    [App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 2)];
                                                     App Opapp [Var (Long «List» (Short «length»)); Var (Short «v32»)]]];
                                               App ListAppend
                                                 [App Opapp
                                                    [App Opapp [Var (Long «List» (Short «map»)); Var (Short «snd»)];
                                                     Var (Short «v26»)]; Var (Short «v49»)]]; Var (Short «v56»)])
                                        (Mat (Var (Short «v25»))
                                           [(Pcon NONE [Pvar «v24»; Pvar «v23»],
                                             Let (SOME «v15»)
                                               (App Opapp
                                                  [App Opapp
                                                     [Var (Long «List» (Short «filter»));
                                                      Fun «v22»
                                                        (Mat (Var (Short «v22»))
                                                           [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                                                             Mat (Var (Short «v20»))
                                                               [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                                                                 Mat (Var (Short «v18»))
                                                                   [(Pcon NONE [Pvar «v17»; Pvar «v16»],
                                                                     App Opapp
                                                                       [Var (Long «Option» (Short «isSome»));
                                                                        App Opapp
                                                                          [App Opapp
                                                                             [Var (Short «sptree_lookup»);
                                                                              Var (Short «v17»)]; Var (Short «v24»)]])])])])];
                                                   Var (Short «v26»)])
                                               (Let (SOME «v7»)
                                                  (App Opapp
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var (Long «List» (Short «foldr»));
                                                            Fun «v14»
                                                              (Mat (Var (Short «v14»))
                                                                 [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                                                                   App Opapp
                                                                     [Mat (Var (Short «v13»))
                                                                        [(Pcon NONE [Pvar «v11»; Pvar «v10»],
                                                                          Fun «v9»
                                                                            (Fun «v8»
                                                                               (Con
                                                                                  (SOME
                                                                                     (Long «explorerProg» (Short «Let»)))
                                                                                  [Var (Short «v53»);
                                                                                   Con (SOME (Short «Some»))
                                                                                     [Var (Short «v10»)];
                                                                                   Con
                                                                                     (SOME
                                                                                        (Long «explorerProg»
                                                                                           (Short «App»)))
                                                                                     [Var (Short «v53»);
                                                                                      Con
                                                                                        (SOME
                                                                                           (Long «explorerProg»
                                                                                              (Short «El»)))
                                                                                        [Var (Short «v11»)];
                                                                                      Con (SOME (Short «::»))
                                                                                        [Var (Short «v45»);
                                                                                         Con (SOME (Short «[]»)) []]];
                                                                                   Var (Short «v8»)])))];
                                                                      Var (Short «v12»)])])]; Var (Short «v23»)];
                                                      Var (Short «v15»)])
                                                  (Let (SOME «v6»)
                                                     (If
                                                        (App Opapp [Var (Long «List» (Short «null»)); Var (Short «v15»)])
                                                        (Var (Short «v24»))
                                                        (App Opapp
                                                           [App Opapp
                                                              [App Opapp
                                                                 [Var (Short «sptree_insert_1»); Var (Short «v46»)];
                                                               Con NONE []]; Var (Short «v24»)]))
                                                     (Con NONE [Var (Short «v6»); Var (Short «v7»)]))))])));
                                  (Pcon (SOME (Long «explorerProg» (Short «Pas»))) [Pvar «v39»; Pvar «v38»],
                                   Let (SOME «v37»)
                                     (App Opapp
                                        [Var (Short «flat_pattern_enc_num_to_name»);
                                         App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 1)]])
                                     (Let (SOME «v36»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «flat_pattern_compile_pat_bindings»); Var (Short «v53»)];
                                                  App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 2)]];
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Var (Short «v39»);
                                                     Con NONE
                                                       [App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 1)];
                                                        Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                                          [Var (Short «v53»); Var (Short «v37»)]]]; Var (Short «v49»)]];
                                            Var (Short «v56»)])
                                        (Mat (Var (Short «v36»))
                                           [(Pcon NONE [Pvar «v35»; Pvar «v34»],
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v46»)];
                                                      Con NONE []]; Var (Short «v35»)];
                                                Con (SOME (Long «explorerProg» (Short «Let»)))
                                                  [Var (Short «v53»); Con (SOME (Short «Some»)) [Var (Short «v38»)];
                                                   Var (Short «v45»);
                                                   Con (SOME (Long «explorerProg» (Short «Let»)))
                                                     [Var (Short «v53»); Con (SOME (Short «Some»)) [Var (Short «v37»)];
                                                      Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                                        [Var (Short «v53»); Var (Short «v38»)]; Var (Short «v34»)]]])])));
                                  (Pcon (SOME (Long «explorerProg» (Short «Pref»))) [Pvar «v44»],
                                   Let (SOME «v43»)
                                     (App Opapp
                                        [Var (Short «flat_pattern_enc_num_to_name»);
                                         App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 1)]])
                                     (Let (SOME «v42»)
                                        (App Opapp
                                           [App Opapp
                                              [App Opapp
                                                 [App Opapp
                                                    [Var (Short «flat_pattern_compile_pat_bindings»); Var (Short «v53»)];
                                                  App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 2)]];
                                               Con (SOME (Short «::»))
                                                 [Con NONE
                                                    [Var (Short «v44»);
                                                     Con NONE
                                                       [App (Arith Add IntT) [Var (Short «v52»); Lit (IntLit 1)];
                                                        Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                                          [Var (Short «v53»); Var (Short «v43»)]]]; Var (Short «v49»)]];
                                            Var (Short «v56»)])
                                        (Mat (Var (Short «v42»))
                                           [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                                             Con NONE
                                               [App Opapp
                                                  [App Opapp
                                                     [App Opapp [Var (Short «sptree_insert_1»); Var (Short «v46»)];
                                                      Con NONE []]; Var (Short «v41»)];
                                                Con (SOME (Long «explorerProg» (Short «Let»)))
                                                  [Var (Short «v53»); Con (SOME (Short «Some»)) [Var (Short «v43»)];
                                                   Con (SOME (Long «explorerProg» (Short «App»)))
                                                     [Var (Short «v53»);
                                                      Con (SOME (Long «explorerProg» (Short «El»))) [Lit (IntLit 0)];
                                                      Con (SOME (Short «::»))
                                                        [Var (Short «v45»); Con (SOME (Short «[]»)) []]];
                                                   Var (Short «v40»)]])])))])])])])]))))]
    «flat_pattern_compile_pat_bindings» -/
def flat_pattern_compile_pat_bindings_v : v :=
  Recclosure (merge_env from_cakeProg_env_178 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_compile_pat_bindings"), implode (lit "v53"),
        Fun (implode (lit "v54"))
          (Fun (implode (lit "v55"))
            (Fun (implode (lit "v56"))
              (Mat
                (Con none
                  [Ident («namespace».Short (implode (lit "v54"))), Ident («namespace».Short (implode (lit "v55")))])
                [(Pcon none [Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                    Mat (Ident («namespace».Short (implode (lit "v51"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con none
                            [Con (some («namespace».Short (implode (lit "Ln")))) [],
                              Ident («namespace».Short (implode (lit "v56")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "v50")), Pvar (implode (lit "v49"))],
                          Mat (Ident («namespace».Short (implode (lit "v50"))))
                            [(Pcon none [Pvar (implode (lit "v48")), Pvar (implode (lit "v47"))],
                                Mat (Ident («namespace».Short (implode (lit "v47"))))
                                  [(Pcon none [Pvar (implode (lit "v46")), Pvar (implode (lit "v45"))],
                                      Mat (Ident («namespace».Short (implode (lit "v48"))))
                                        [(Pcon
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Pany")))))
                                              [],
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "flat_pattern_compile_pat_bindings"))),
                                                            Ident («namespace».Short (implode (lit "v53")))],
                                                        Ident («namespace».Short (implode (lit "v52")))],
                                                    Ident («namespace».Short (implode (lit "v49")))],
                                                Ident («namespace».Short (implode (lit "v56")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Pvar")))))
                                              [Pvar (implode (lit "v4"))],
                                            Let (some (implode (lit "v3")))
                                              (App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "flat_pattern_compile_pat_bindings"))),
                                                              Ident («namespace».Short (implode (lit "v53")))],
                                                          Ident («namespace».Short (implode (lit "v52")))],
                                                      Ident («namespace».Short (implode (lit "v49")))],
                                                  Ident («namespace».Short (implode (lit "v56")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "sptree_insert_1"))),
                                                                    Ident («namespace».Short (implode (lit "v46")))],
                                                                Con none []],
                                                            Ident («namespace».Short (implode (lit "v2")))],
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Let")))))
                                                          [Ident («namespace».Short (implode (lit "v53"))),
                                                            Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Ident («namespace».Short (implode (lit "v4")))],
                                                            Ident («namespace».Short (implode (lit "v45"))),
                                                            Ident («namespace».Short (implode (lit "v1")))]])])),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Plit")))))
                                              [Pvar (implode (lit "v5"))],
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [Ident
                                                              («namespace».Short
                                                                (implode (lit "flat_pattern_compile_pat_bindings"))),
                                                            Ident («namespace».Short (implode (lit "v53")))],
                                                        Ident («namespace».Short (implode (lit "v52")))],
                                                    Ident («namespace».Short (implode (lit "v49")))],
                                                Ident («namespace».Short (implode (lit "v56")))]),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Pcon")))))
                                              [Pvar (implode (lit "v33")), Pvar (implode (lit "v32"))],
                                            Let (some (implode (lit "v26")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "List"))
                                                          («namespace».Short (implode (lit "map")))),
                                                      Fun (implode (lit "v31"))
                                                        (Mat (Ident («namespace».Short (implode (lit "v31"))))
                                                          [(Pcon none
                                                                [Pvar (implode (lit "v30")),
                                                                  Pvar (implode (lit "v29"))],
                                                              Let (some (implode (lit "v28")))
                                                                (App (Arith ast.Add IntT)
                                                                  [App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v52"))),
                                                                        ast.Lit (IntLit (int_of_num 1))],
                                                                    Ident («namespace».Short (implode (lit "v30")))])
                                                                (Let (some (implode (lit "v27")))
                                                                  (App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode
                                                                            (lit "flat_pattern_enc_num_to_name"))),
                                                                      Ident («namespace».Short (implode (lit "v28")))])
                                                                  (Con none
                                                                    [Con none
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v30"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v27")))],
                                                                      Con none
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v29"))),
                                                                          Con none
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v28"))),
                                                                              Con
                                                                                (some
                                                                                  («namespace».Long
                                                                                    (implode (lit "explorerProg"))
                                                                                    («namespace».Short
                                                                                      (implode (lit "Var_local")))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v53"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v27")))]]]])))])],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_bvlProg"))
                                                              («namespace».Short (implode (lit "misc_enumerate")))),
                                                          ast.Lit (IntLit (int_of_num 0))],
                                                      Ident («namespace».Short (implode (lit "v32")))]])
                                              (Let (some (implode (lit "v25")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit "flat_pattern_compile_pat_bindings"))),
                                                                Ident («namespace».Short (implode (lit "v53")))],
                                                            App (Arith ast.Add IntT)
                                                              [App (Arith ast.Add IntT)
                                                                  [Ident («namespace».Short (implode (lit "v52"))),
                                                                    ast.Lit (IntLit (int_of_num 2))],
                                                                App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "length")))),
                                                                    Ident («namespace».Short (implode (lit "v32")))]]],
                                                        App ListAppend
                                                          [App Opapp
                                                              [App Opapp
                                                                  [Ident
                                                                      («namespace».Long (implode (lit "List"))
                                                                        («namespace».Short (implode (lit "map")))),
                                                                    Ident («namespace».Short (implode (lit "snd")))],
                                                                Ident («namespace».Short (implode (lit "v26")))],
                                                            Ident («namespace».Short (implode (lit "v49")))]],
                                                    Ident («namespace».Short (implode (lit "v56")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v25"))))
                                                  [(Pcon none [Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                                                      Let (some (implode (lit "v15")))
                                                        (App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Long (implode (lit "List"))
                                                                    («namespace».Short (implode (lit "filter")))),
                                                                Fun (implode (lit "v22"))
                                                                  (Mat (Ident («namespace».Short (implode (lit "v22"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v21")),
                                                                            Pvar (implode (lit "v20"))],
                                                                        Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v20"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v19")),
                                                                                  Pvar (implode (lit "v18"))],
                                                                              Mat
                                                                                (Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v18"))))
                                                                                [(Pcon none
                                                                                      [Pvar (implode (lit "v17")),
                                                                                        Pvar (implode (lit "v16"))],
                                                                                    App Opapp
                                                                                      [Ident
                                                                                          («namespace».Long
                                                                                            (implode (lit "Option"))
                                                                                            («namespace».Short
                                                                                              (implode
                                                                                                (lit "isSome")))),
                                                                                        App Opapp
                                                                                          [App Opapp
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit
                                                                                                        "sptree_lookup"))),
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v17")))],
                                                                                            Ident
                                                                                              («namespace».Short
                                                                                                (implode
                                                                                                  (lit
                                                                                                    "v24")))]])])])])],
                                                            Ident («namespace».Short (implode (lit "v26")))])
                                                        (Let (some (implode (lit "v7")))
                                                          (App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Long (implode (lit "List"))
                                                                          («namespace».Short (implode (lit "foldr")))),
                                                                      Fun (implode (lit "v14"))
                                                                        (Mat
                                                                          (Ident
                                                                            («namespace».Short (implode (lit "v14"))))
                                                                          [(Pcon none
                                                                                [Pvar (implode (lit "v13")),
                                                                                  Pvar (implode (lit "v12"))],
                                                                              App Opapp
                                                                                [Mat
                                                                                    (Ident
                                                                                      («namespace».Short
                                                                                        (implode (lit "v13"))))
                                                                                    [(Pcon none
                                                                                          [Pvar (implode (lit "v11")),
                                                                                            Pvar (implode (lit "v10"))],
                                                                                        Fun (implode (lit "v9"))
                                                                                          (Fun (implode (lit "v8"))
                                                                                            (Con
                                                                                              (some
                                                                                                («namespace».Long
                                                                                                  (implode
                                                                                                    (lit
                                                                                                      "explorerProg"))
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "Let")))))
                                                                                              [Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v53"))),
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Short
                                                                                                      (implode
                                                                                                        (lit "Some"))))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "v10")))],
                                                                                                Con
                                                                                                  (some
                                                                                                    («namespace».Long
                                                                                                      (implode
                                                                                                        (lit
                                                                                                          "explorerProg"))
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit
                                                                                                            "App")))))
                                                                                                  [Ident
                                                                                                      («namespace».Short
                                                                                                        (implode
                                                                                                          (lit "v53"))),
                                                                                                    Con
                                                                                                      (some
                                                                                                        («namespace».Long
                                                                                                          (implode
                                                                                                            (lit
                                                                                                              "explorerProg"))
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "El")))))
                                                                                                      [Ident
                                                                                                          («namespace».Short
                                                                                                            (implode
                                                                                                              (lit
                                                                                                                "v11")))],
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
                                                                                                                "v45"))),
                                                                                                        Con
                                                                                                          (some
                                                                                                            («namespace».Short
                                                                                                              (implode
                                                                                                                (lit
                                                                                                                  "[]"))))
                                                                                                          []]],
                                                                                                Ident
                                                                                                  («namespace».Short
                                                                                                    (implode
                                                                                                      (lit "v8")))])))],
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v12")))])])],
                                                                  Ident («namespace».Short (implode (lit "v23")))],
                                                              Ident («namespace».Short (implode (lit "v15")))])
                                                          (Let (some (implode (lit "v6")))
                                                            (ast.If
                                                              (App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "List"))
                                                                      («namespace».Short (implode (lit "null")))),
                                                                  Ident («namespace».Short (implode (lit "v15")))])
                                                              (Ident («namespace».Short (implode (lit "v24"))))
                                                              (App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short
                                                                              (implode (lit "sptree_insert_1"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v46")))],
                                                                      Con none []],
                                                                  Ident («namespace».Short (implode (lit "v24")))]))
                                                            (Con none
                                                              [Ident («namespace».Short (implode (lit "v6"))),
                                                                Ident («namespace».Short (implode (lit "v7")))]))))]))),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Pas")))))
                                              [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                                            Let (some (implode (lit "v37")))
                                              (App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "flat_pattern_enc_num_to_name"))),
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v52"))),
                                                      ast.Lit (IntLit (int_of_num 1))]])
                                              (Let (some (implode (lit "v36")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit "flat_pattern_compile_pat_bindings"))),
                                                                Ident («namespace».Short (implode (lit "v53")))],
                                                            App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v52"))),
                                                                ast.Lit (IntLit (int_of_num 2))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Ident («namespace».Short (implode (lit "v39"))),
                                                                Con none
                                                                  [App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v52"))),
                                                                        ast.Lit (IntLit (int_of_num 1))],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_local")))))
                                                                      [Ident («namespace».Short (implode (lit "v53"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v37")))]]],
                                                            Ident («namespace».Short (implode (lit "v49")))]],
                                                    Ident («namespace».Short (implode (lit "v56")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v36"))))
                                                  [(Pcon none [Pvar (implode (lit "v35")), Pvar (implode (lit "v34"))],
                                                      Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_insert_1"))),
                                                                      Ident («namespace».Short (implode (lit "v46")))],
                                                                  Con none []],
                                                              Ident («namespace».Short (implode (lit "v35")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Let")))))
                                                            [Ident («namespace».Short (implode (lit "v53"))),
                                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Ident («namespace».Short (implode (lit "v38")))],
                                                              Ident («namespace».Short (implode (lit "v45"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Let")))))
                                                                [Ident («namespace».Short (implode (lit "v53"))),
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Ident («namespace».Short (implode (lit "v37")))],
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short
                                                                          (implode (lit "Var_local")))))
                                                                    [Ident («namespace».Short (implode (lit "v53"))),
                                                                      Ident («namespace».Short (implode (lit "v38")))],
                                                                  Ident
                                                                    («namespace».Short (implode (lit "v34")))]]])]))),
                                          (Pcon
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Pref")))))
                                              [Pvar (implode (lit "v44"))],
                                            Let (some (implode (lit "v43")))
                                              (App Opapp
                                                [Ident
                                                    («namespace».Short (implode (lit "flat_pattern_enc_num_to_name"))),
                                                  App (Arith ast.Add IntT)
                                                    [Ident («namespace».Short (implode (lit "v52"))),
                                                      ast.Lit (IntLit (int_of_num 1))]])
                                              (Let (some (implode (lit "v42")))
                                                (App Opapp
                                                  [App Opapp
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit "flat_pattern_compile_pat_bindings"))),
                                                                Ident («namespace».Short (implode (lit "v53")))],
                                                            App (Arith ast.Add IntT)
                                                              [Ident («namespace».Short (implode (lit "v52"))),
                                                                ast.Lit (IntLit (int_of_num 2))]],
                                                        Con (some («namespace».Short (implode (lit "::"))))
                                                          [Con none
                                                              [Ident («namespace».Short (implode (lit "v44"))),
                                                                Con none
                                                                  [App (Arith ast.Add IntT)
                                                                      [Ident («namespace».Short (implode (lit "v52"))),
                                                                        ast.Lit (IntLit (int_of_num 1))],
                                                                    Con
                                                                      (some
                                                                        («namespace».Long (implode (lit "explorerProg"))
                                                                          («namespace».Short
                                                                            (implode (lit "Var_local")))))
                                                                      [Ident («namespace».Short (implode (lit "v53"))),
                                                                        Ident
                                                                          («namespace».Short (implode (lit "v43")))]]],
                                                            Ident («namespace».Short (implode (lit "v49")))]],
                                                    Ident («namespace».Short (implode (lit "v56")))])
                                                (Mat (Ident («namespace».Short (implode (lit "v42"))))
                                                  [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                                                      Con none
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident
                                                                        («namespace».Short
                                                                          (implode (lit "sptree_insert_1"))),
                                                                      Ident («namespace».Short (implode (lit "v46")))],
                                                                  Con none []],
                                                              Ident («namespace».Short (implode (lit "v41")))],
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "Let")))))
                                                            [Ident («namespace».Short (implode (lit "v53"))),
                                                              Con (some («namespace».Short (implode (lit "Some"))))
                                                                [Ident («namespace».Short (implode (lit "v43")))],
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "App")))))
                                                                [Ident («namespace».Short (implode (lit "v53"))),
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "El")))))
                                                                    [ast.Lit (IntLit (int_of_num 0))],
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Ident («namespace».Short (implode (lit "v45"))),
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]],
                                                              Ident
                                                                («namespace».Short
                                                                  (implode (lit "v40")))]])])))])])])])]))))]
    (implode (lit "flat_pattern_compile_pat_bindings"))

/- HOL4: from_cakeProg_env_179 =
  write «flat_pattern_compile_pat_bindings» flat_pattern_compile_pat_bindings_v from_cakeProg_env_178 -/
def from_cakeProg_env_179 : sem_env v :=
  write (implode (lit "flat_pattern_compile_pat_bindings")) flat_pattern_compile_pat_bindings_v from_cakeProg_env_178

/- HOL4: flat_pattern_compile_pat_rhs_v =
  Closure (merge_env from_cakeProg_env_179 (merge_env from_flatProg_env_54 init_env)) «v4»
    (Fun «v3»
       (Fun «v5»
          (Fun «v6»
             (Mat (Var (Short «v6»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  App Opapp
                    [Var (Short «snd»);
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_pat_bindings»); Var (Short «v4»)];
                              App (Arith Add IntT) [Var (Short «v3»); Lit (IntLit 1)]];
                           Con (SOME (Short «::»))
                             [Con NONE [Var (Short «v2»); Con NONE [Var (Short «v3»); Var (Short «v5»)]];
                              Con (SOME (Short «[]»)) []]]; Var (Short «v1»)]])])))) -/
def flat_pattern_compile_pat_rhs_v : v :=
  Closure (merge_env from_cakeProg_env_179 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v4"))
    (Fun (implode (lit "v3"))
      (Fun (implode (lit "v5"))
        (Fun (implode (lit "v6"))
          (Mat (Ident («namespace».Short (implode (lit "v6"))))
            [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                App Opapp
                  [Ident («namespace».Short (implode (lit "snd"))),
                    App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pattern_compile_pat_bindings"))),
                                    Ident («namespace».Short (implode (lit "v4")))],
                                App (Arith ast.Add IntT)
                                  [Ident («namespace».Short (implode (lit "v3"))), ast.Lit (IntLit (int_of_num 1))]],
                            Con (some («namespace».Short (implode (lit "::"))))
                              [Con none
                                  [Ident («namespace».Short (implode (lit "v2"))),
                                    Con none
                                      [Ident («namespace».Short (implode (lit "v3"))),
                                        Ident («namespace».Short (implode (lit "v5")))]],
                                Con (some («namespace».Short (implode (lit "[]")))) []]],
                        Ident («namespace».Short (implode (lit "v1")))]])]))))

/- HOL4: from_cakeProg_env_180 =
  write «flat_pattern_compile_pat_rhs» flat_pattern_compile_pat_rhs_v from_cakeProg_env_179 -/
def from_cakeProg_env_180 : sem_env v :=
  write (implode (lit "flat_pattern_compile_pat_rhs")) flat_pattern_compile_pat_rhs_v from_cakeProg_env_179

/- HOL4: flat_pattern_naive_pattern_match_v =
  Recclosure (merge_env from_cakeProg_env_180 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_naive_pattern_match»,«v17»,
      Fun «v18»
        (Mat (Var (Short «v18»))
           [(Pcon (SOME (Short «[]»)) [],
             App Opapp
               [App Opapp [Var (Short «flatlang_bool»); Var (Short «v17»)];
                App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]);
            (Pcon (SOME (Short «::»)) [Pvar «v16»; Pvar «v15»],
             Mat (Var (Short «v16»))
               [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                 Mat (Var (Short «v14»))
                   [(Pcon (SOME (Long «explorerProg» (Short «Pany»))) [],
                     App Opapp
                       [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v17»)];
                        Var (Short «v15»)]);
                    (Pcon (SOME (Long «explorerProg» (Short «Pvar»))) [Pvar «v1»],
                     App Opapp
                       [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v17»)];
                        Var (Short «v15»)]);
                    (Pcon (SOME (Long «explorerProg» (Short «Plit»))) [Pvar «v2»],
                     App Opapp
                       [App Opapp
                          [App Opapp
                             [App Opapp [Var (Short «flatlang_smartif»); Var (Short «v17»)];
                              Con (SOME (Long «explorerProg» (Short «App»)))
                                [Var (Short «v17»);
                                 Con (SOME (Long «explorerProg» (Short «Src»)))
                                   [Con (SOME (Long «Ast» (Short «Equality»))) []];
                                 Con (SOME (Short «::»))
                                   [Var (Short «v13»);
                                    Con (SOME (Short «::»))
                                      [Con (SOME (Long «explorerProg» (Short «Lit»)))
                                         [Var (Short «v17»); Var (Short «v2»)]; Con (SOME (Short «[]»)) []]]]];
                           App Opapp
                             [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v17»)];
                              Var (Short «v15»)]];
                        App Opapp
                          [App Opapp [Var (Short «flatlang_bool»); Var (Short «v17»)];
                           App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Pcon»))) [Pvar «v9»; Pvar «v8»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «None»)) [],
                         App Opapp
                           [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v17»)];
                            App ListAppend
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «List» (Short «mapi»));
                                     Fun «v4»
                                       (Fun «v3»
                                          (Con NONE
                                             [Var (Short «v3»);
                                              Con (SOME (Long «explorerProg» (Short «App»)))
                                                [Var (Short «v17»);
                                                 Con (SOME (Long «explorerProg» (Short «El»))) [Var (Short «v4»)];
                                                 Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]]))];
                                  Var (Short «v8»)]; Var (Short «v15»)]]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v7»],
                         App Opapp
                           [App Opapp
                              [App Opapp
                                 [App Opapp [Var (Short «flatlang_smartif»); Var (Short «v17»)];
                                  Con (SOME (Long «explorerProg» (Short «App»)))
                                    [Var (Short «v17»);
                                     Con (SOME (Long «explorerProg» (Short «Tagleneq»)))
                                       [App Opapp
                                          [App Opapp
                                             [Var (Long «from_flatProg» (Short «flatlang_encode_ctor_tag»));
                                              App Opapp [Var (Short «fst»); Var (Short «v7»)]];
                                           App Opapp
                                             [App Opapp [Var (Long «Option» (Short «map»)); Var (Short «fst»)];
                                              App Opapp [Var (Short «snd»); Var (Short «v7»)]]];
                                        App Opapp [Var (Long «List» (Short «length»)); Var (Short «v8»)]];
                                     Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]];
                               App Opapp
                                 [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v17»)];
                                  App ListAppend
                                    [App Opapp
                                       [App Opapp
                                          [Var (Long «List» (Short «mapi»));
                                           Fun «v6»
                                             (Fun «v5»
                                                (Con NONE
                                                   [Var (Short «v5»);
                                                    Con (SOME (Long «explorerProg» (Short «App»)))
                                                      [Var (Short «v17»);
                                                       Con (SOME (Long «explorerProg» (Short «El»))) [Var (Short «v6»)];
                                                       Con (SOME (Short «::»))
                                                         [Var (Short «v13»); Con (SOME (Short «[]»)) []]]]))];
                                        Var (Short «v8»)]; Var (Short «v15»)]]];
                            App Opapp
                              [App Opapp [Var (Short «flatlang_bool»); Var (Short «v17»)];
                               App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]])]);
                    (Pcon (SOME (Long «explorerProg» (Short «Pas»))) [Pvar «v11»; Pvar «v10»],
                     App Opapp
                       [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v17»)];
                        Con (SOME (Short «::»)) [Con NONE [Var (Short «v11»); Var (Short «v13»)]; Var (Short «v15»)]]);
                    (Pcon (SOME (Long «explorerProg» (Short «Pref»))) [Pvar «v12»],
                     App Opapp
                       [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v17»)];
                        Con (SOME (Short «::»))
                          [Con NONE
                             [Var (Short «v12»);
                              Con (SOME (Long «explorerProg» (Short «App»)))
                                [Var (Short «v17»); Con (SOME (Long «explorerProg» (Short «El»))) [Lit (IntLit 0)];
                                 Con (SOME (Short «::»)) [Var (Short «v13»); Con (SOME (Short «[]»)) []]]];
                           Var (Short «v15»)]])])])]))] «flat_pattern_naive_pattern_match» -/
def flat_pattern_naive_pattern_match_v : v :=
  Recclosure (merge_env from_cakeProg_env_180 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_naive_pattern_match"), implode (lit "v17"),
        Fun (implode (lit "v18"))
          (Mat (Ident («namespace».Short (implode (lit "v18"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                        Ident («namespace».Short (implode (lit "v17")))],
                    App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                Mat (Ident («namespace».Short (implode (lit "v16"))))
                  [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Mat (Ident («namespace».Short (implode (lit "v14"))))
                        [(Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Pany")))))
                              [],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pattern_naive_pattern_match"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v15")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Pvar")))))
                              [Pvar (implode (lit "v1"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pattern_naive_pattern_match"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Ident («namespace».Short (implode (lit "v15")))]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Plit")))))
                              [Pvar (implode (lit "v2"))],
                            App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "flatlang_smartif"))),
                                            Ident («namespace».Short (implode (lit "v17")))],
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "App")))))
                                          [Ident («namespace».Short (implode (lit "v17"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "Src")))))
                                              [Con
                                                  (some
                                                    («namespace».Long (implode (lit "Ast"))
                                                      («namespace».Short (implode (lit "Equality")))))
                                                  []],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                Con (some («namespace».Short (implode (lit "::"))))
                                                  [Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Lit")))))
                                                      [Ident («namespace».Short (implode (lit "v17"))),
                                                        Ident («namespace».Short (implode (lit "v2")))],
                                                    Con (some («namespace».Short (implode (lit "[]")))) []]]]],
                                    App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_pattern_naive_pattern_match"))),
                                            Ident («namespace».Short (implode (lit "v17")))],
                                        Ident («namespace».Short (implode (lit "v15")))]],
                                App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                        Ident («namespace».Short (implode (lit "v17")))],
                                    App (Test (Compare Lt) IntT)
                                      [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Pcon")))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Mat (Ident («namespace».Short (implode (lit "v9"))))
                              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                  App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_pattern_naive_pattern_match"))),
                                          Ident («namespace».Short (implode (lit "v17")))],
                                      App ListAppend
                                        [App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Long (implode (lit "List"))
                                                      («namespace».Short (implode (lit "mapi")))),
                                                  Fun (implode (lit "v4"))
                                                    (Fun (implode (lit "v3"))
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v3"))),
                                                          Con
                                                            (some
                                                              («namespace».Long (implode (lit "explorerProg"))
                                                                («namespace».Short (implode (lit "App")))))
                                                            [Ident («namespace».Short (implode (lit "v17"))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "El")))))
                                                                [Ident («namespace».Short (implode (lit "v4")))],
                                                              Con (some («namespace».Short (implode (lit "::"))))
                                                                [Ident («namespace».Short (implode (lit "v13"))),
                                                                  Con (some («namespace».Short (implode (lit "[]"))))
                                                                    []]]]))],
                                              Ident («namespace».Short (implode (lit "v8")))],
                                          Ident («namespace».Short (implode (lit "v15")))]]),
                                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v7"))],
                                  App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "flatlang_smartif"))),
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "App")))))
                                                [Ident («namespace».Short (implode (lit "v17"))),
                                                  Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Tagleneq")))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_flatProg"))
                                                                  («namespace».Short
                                                                    (implode (lit "flatlang_encode_ctor_tag")))),
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "fst"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))]],
                                                          App Opapp
                                                            [App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "Option"))
                                                                      («namespace».Short (implode (lit "map")))),
                                                                  Ident («namespace».Short (implode (lit "fst")))],
                                                              App Opapp
                                                                [Ident («namespace».Short (implode (lit "snd"))),
                                                                  Ident («namespace».Short (implode (lit "v7")))]]],
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "length")))),
                                                          Ident («namespace».Short (implode (lit "v8")))]],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [Ident («namespace».Short (implode (lit "v13"))),
                                                      Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                          App Opapp
                                            [App Opapp
                                                [Ident
                                                    («namespace».Short
                                                      (implode (lit "flat_pattern_naive_pattern_match"))),
                                                  Ident («namespace».Short (implode (lit "v17")))],
                                              App ListAppend
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "List"))
                                                              («namespace».Short (implode (lit "mapi")))),
                                                          Fun (implode (lit "v6"))
                                                            (Fun (implode (lit "v5"))
                                                              (Con none
                                                                [Ident («namespace».Short (implode (lit "v5"))),
                                                                  Con
                                                                    (some
                                                                      («namespace».Long (implode (lit "explorerProg"))
                                                                        («namespace».Short (implode (lit "App")))))
                                                                    [Ident («namespace».Short (implode (lit "v17"))),
                                                                      Con
                                                                        (some
                                                                          («namespace».Long
                                                                            (implode (lit "explorerProg"))
                                                                            («namespace».Short (implode (lit "El")))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v6")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "::"))))
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "v13"))),
                                                                          Con
                                                                            (some
                                                                              («namespace».Short (implode (lit "[]"))))
                                                                            []]]]))],
                                                      Ident («namespace».Short (implode (lit "v8")))],
                                                  Ident («namespace».Short (implode (lit "v15")))]]],
                                      App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                              Ident («namespace».Short (implode (lit "v17")))],
                                          App (Test (Compare Lt) IntT)
                                            [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]])]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Pas")))))
                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pattern_naive_pattern_match"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Ident («namespace».Short (implode (lit "v11"))),
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v15")))]]),
                          (Pcon
                              (some
                                («namespace».Long (implode (lit "explorerProg"))
                                  («namespace».Short (implode (lit "Pref")))))
                              [Pvar (implode (lit "v12"))],
                            App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pattern_naive_pattern_match"))),
                                    Ident («namespace».Short (implode (lit "v17")))],
                                Con (some («namespace».Short (implode (lit "::"))))
                                  [Con none
                                      [Ident («namespace».Short (implode (lit "v12"))),
                                        Con
                                          (some
                                            («namespace».Long (implode (lit "explorerProg"))
                                              («namespace».Short (implode (lit "App")))))
                                          [Ident («namespace».Short (implode (lit "v17"))),
                                            Con
                                              (some
                                                («namespace».Long (implode (lit "explorerProg"))
                                                  («namespace».Short (implode (lit "El")))))
                                              [ast.Lit (IntLit (int_of_num 0))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [Ident («namespace».Short (implode (lit "v13"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                    Ident («namespace».Short (implode (lit "v15")))]])])])]))]
    (implode (lit "flat_pattern_naive_pattern_match"))

/- HOL4: from_cakeProg_env_181 =
  write «flat_pattern_naive_pattern_match» flat_pattern_naive_pattern_match_v from_cakeProg_env_180 -/
def from_cakeProg_env_181 : sem_env v :=
  write (implode (lit "flat_pattern_naive_pattern_match")) flat_pattern_naive_pattern_match_v from_cakeProg_env_180

/- HOL4: flat_pattern_naive_pattern_matches_v =
  Recclosure (merge_env from_cakeProg_env_181 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_naive_pattern_matches»,«v5»,
      Fun «v6»
        (Fun «v7»
           (Fun «v8»
              (Mat (Var (Short «v7»))
                 [(Pcon (SOME (Short «[]»)) [],Var (Short «v8»));
                  (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
                   Mat (Var (Short «v4»))
                     [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                       App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp [Var (Short «flatlang_smartif»); Var (Short «v5»)];
                                App Opapp
                                  [App Opapp [Var (Short «flat_pattern_naive_pattern_match»); Var (Short «v5»)];
                                   Con (SOME (Short «::»))
                                     [Con NONE [Var (Short «v2»); Var (Short «v6»)]; Con (SOME (Short «[]»)) []]]];
                             Var (Short «v1»)];
                          App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «flat_pattern_naive_pattern_matches»); Var (Short «v5»)];
                                   Var (Short «v6»)]; Var (Short «v3»)]; Var (Short «v8»)]])])]))))]
    «flat_pattern_naive_pattern_matches» -/
def flat_pattern_naive_pattern_matches_v : v :=
  Recclosure (merge_env from_cakeProg_env_181 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_naive_pattern_matches"), implode (lit "v5"),
        Fun (implode (lit "v6"))
          (Fun (implode (lit "v7"))
            (Fun (implode (lit "v8"))
              (Mat (Ident («namespace».Short (implode (lit "v7"))))
                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                    Ident («namespace».Short (implode (lit "v8")))),
                  (Pcon (some («namespace».Short (implode (lit "::"))))
                      [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                    Mat (Ident («namespace».Short (implode (lit "v4"))))
                      [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "flatlang_smartif"))),
                                          Ident («namespace».Short (implode (lit "v5")))],
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short (implode (lit "flat_pattern_naive_pattern_match"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Con (some («namespace».Short (implode (lit "::"))))
                                            [Con none
                                                [Ident («namespace».Short (implode (lit "v2"))),
                                                  Ident («namespace».Short (implode (lit "v6")))],
                                              Con (some («namespace».Short (implode (lit "[]")))) []]]],
                                  Ident («namespace».Short (implode (lit "v1")))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Short
                                                  (implode (lit "flat_pattern_naive_pattern_matches"))),
                                              Ident («namespace».Short (implode (lit "v5")))],
                                          Ident («namespace».Short (implode (lit "v6")))],
                                      Ident («namespace».Short (implode (lit "v3")))],
                                  Ident («namespace».Short (implode (lit "v8")))]])])]))))]
    (implode (lit "flat_pattern_naive_pattern_matches"))

/- HOL4: from_cakeProg_env_182 =
  write «flat_pattern_naive_pattern_matches» flat_pattern_naive_pattern_matches_v from_cakeProg_env_181 -/
def from_cakeProg_env_182 : sem_env v :=
  write (implode (lit "flat_pattern_naive_pattern_matches")) flat_pattern_naive_pattern_matches_v from_cakeProg_env_181

/- HOL4: flat_pattern_encode_pat_v =
  Recclosure (merge_env from_cakeProg_env_182 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_encode_pat»,«v18»,
      Mat (Var (Short «v18»))
        [(Pcon (SOME (Long «explorerProg» (Short «Pany»))) [],Con (SOME (Short «Any»)) []);
         (Pcon (SOME (Long «explorerProg» (Short «Pvar»))) [Pvar «v1»],Con (SOME (Short «Any»)) []);
         (Pcon (SOME (Long «explorerProg» (Short «Plit»))) [Pvar «v2»],Con (SOME (Short «Lit»)) [Var (Short «v2»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Pcon»))) [Pvar «v14»; Pvar «v13»],
          Con (SOME (Short «Cons»))
            [Mat (Var (Short «v14»))
               [(Pcon (SOME (Short «None»)) [],Con (SOME (Short «None»)) []);
                (Pcon (SOME (Short «Some»)) [Pvar «v11»],
                 Mat (Var (Short «v11»))
                   [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                     Mat (Var (Short «v9»))
                       [(Pcon (SOME (Short «None»)) [],
                         Con (SOME (Short «Some»))
                           [Con NONE
                              [App Opapp
                                 [App Opapp
                                    [Var (Long «from_flatProg» (Short «flatlang_encode_ctor_tag»)); Var (Short «v10»)];
                                  Con (SOME (Short «None»)) []]; Con (SOME (Short «None»)) []]]);
                        (Pcon (SOME (Short «Some»)) [Pvar «v8»],
                         Mat (Var (Short «v8»))
                           [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                             Con (SOME (Short «Some»))
                               [Con NONE
                                  [App Opapp
                                     [App Opapp
                                        [Var (Long «from_flatProg» (Short «flatlang_encode_ctor_tag»));
                                         Var (Short «v10»)]; Con (SOME (Short «Some»)) [Var (Short «v7»)]];
                                   Con (SOME (Short «Some»))
                                     [App Opapp
                                        [App Opapp
                                           [Var (Long «List» (Short «map»));
                                            Fun «v5»
                                              (Mat (Var (Short «v5»))
                                                 [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                   Con NONE
                                                     [App Opapp
                                                        [App Opapp
                                                           [Var
                                                              (Long «from_flatProg» (Short «flatlang_encode_ctor_tag»));
                                                            Var (Short «v4»)];
                                                         Con (SOME (Short «Some»)) [Var (Short «v7»)]];
                                                      Var (Short «v3»)])])]; Var (Short «v6»)]]]])])])])];
             App Opapp
               [App Opapp
                  [Var (Long «List» (Short «map»));
                   Fun «v12» (App Opapp [Var (Short «flat_pattern_encode_pat»); Var (Short «v12»)])]; Var (Short «v13»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Pas»))) [Pvar «v16»; Pvar «v15»],
          App Opapp [Var (Short «flat_pattern_encode_pat»); Var (Short «v16»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Pref»))) [Pvar «v17»],
          Con (SOME (Short «Ref»)) [App Opapp [Var (Short «flat_pattern_encode_pat»); Var (Short «v17»)]])])]
    «flat_pattern_encode_pat» -/
def flat_pattern_encode_pat_v : v :=
  Recclosure (merge_env from_cakeProg_env_182 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_encode_pat"), implode (lit "v18"),
        Mat (Ident («namespace».Short (implode (lit "v18"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pany"))))) [],
              Con (some («namespace».Short (implode (lit "Any")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Any")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "Lit")))) [Ident («namespace».Short (implode (lit "v2")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              Con (some («namespace».Short (implode (lit "Cons"))))
                [Mat (Ident («namespace».Short (implode (lit "v14"))))
                    [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                        Con (some («namespace».Short (implode (lit "None")))) []),
                      (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v11"))],
                        Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                    Con (some («namespace».Short (implode (lit "Some"))))
                                      [Con none
                                          [App Opapp
                                              [App Opapp
                                                  [Ident
                                                      («namespace».Long (implode (lit "from_flatProg"))
                                                        («namespace».Short (implode (lit "flatlang_encode_ctor_tag")))),
                                                    Ident («namespace».Short (implode (lit "v10")))],
                                                Con (some («namespace».Short (implode (lit "None")))) []],
                                            Con (some («namespace».Short (implode (lit "None")))) []]]),
                                  (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v8"))],
                                    Mat (Ident («namespace».Short (implode (lit "v8"))))
                                      [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                                          Con (some («namespace».Short (implode (lit "Some"))))
                                            [Con none
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_flatProg"))
                                                              («namespace».Short
                                                                (implode (lit "flatlang_encode_ctor_tag")))),
                                                          Ident («namespace».Short (implode (lit "v10")))],
                                                      Con (some («namespace».Short (implode (lit "Some"))))
                                                        [Ident («namespace».Short (implode (lit "v7")))]],
                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "List"))
                                                                  («namespace».Short (implode (lit "map")))),
                                                              Fun (implode (lit "v5"))
                                                                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v4")),
                                                                          Pvar (implode (lit "v3"))],
                                                                      Con none
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Long
                                                                                      (implode (lit "from_flatProg"))
                                                                                      («namespace».Short
                                                                                        (implode
                                                                                          (lit
                                                                                            "flatlang_encode_ctor_tag")))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v4")))],
                                                                              Con
                                                                                (some
                                                                                  («namespace».Short
                                                                                    (implode (lit "Some"))))
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v7")))]],
                                                                          Ident
                                                                            («namespace».Short
                                                                              (implode (lit "v3")))])])],
                                                          Ident («namespace».Short (implode (lit "v6")))]]]])])])])],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v12"))
                            (App Opapp
                              [Ident («namespace».Short (implode (lit "flat_pattern_encode_pat"))),
                                Ident («namespace».Short (implode (lit "v12")))])],
                      Ident («namespace».Short (implode (lit "v13")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flat_pattern_encode_pat"))),
                  Ident («namespace».Short (implode (lit "v16")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v17"))],
              Con (some («namespace».Short (implode (lit "Ref"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pattern_encode_pat"))),
                      Ident («namespace».Short (implode (lit "v17")))]])])]
    (implode (lit "flat_pattern_encode_pat"))

/- HOL4: from_cakeProg_env_183 = write «flat_pattern_encode_pat» flat_pattern_encode_pat_v from_cakeProg_env_182 -/
def from_cakeProg_env_183 : sem_env v :=
  write (implode (lit "flat_pattern_encode_pat")) flat_pattern_encode_pat_v from_cakeProg_env_182

/- HOL4: flat_pattern_simp_guard_v =
  Recclosure (merge_env from_cakeProg_env_183 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_simp_guard»,«v27»,
      Mat (Var (Short «v27»))
        [(Pcon (SOME (Short «Postest»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «Postest»)) [Var (Short «v2»); Var (Short «v1»)]);
         (Pcon (SOME (Short «Not»)) [Pvar «v18»],
          Let (SOME «v17») (App Opapp [Var (Short «flat_pattern_simp_guard»); Var (Short «v18»)])
            (Mat (Var (Short «v17»))
               [(Pcon (SOME (Short «Postest»)) [Pvar «v4»; Pvar «v3»],Con (SOME (Short «Not»)) [Var (Short «v17»)]);
                (Pcon (SOME (Short «Not»)) [Pvar «v12»],
                 Mat (Var (Short «v12»))
                   [(Pcon (SOME (Short «Postest»)) [Pvar «v6»; Pvar «v5»],
                     Con (SOME (Short «Postest»)) [Var (Short «v6»); Var (Short «v5»)]);
                    (Pcon (SOME (Short «Not»)) [Pvar «v7»],Con (SOME (Short «Not»)) [Var (Short «v7»)]);
                    (Pcon (SOME (Short «Conj»)) [Pvar «v9»; Pvar «v8»],
                     Con (SOME (Short «Conj»)) [Var (Short «v9»); Var (Short «v8»)]);
                    (Pcon (SOME (Short «Disj»)) [Pvar «v11»; Pvar «v10»],
                     Con (SOME (Short «Disj»)) [Var (Short «v11»); Var (Short «v10»)]);
                    (Pcon (SOME (Short «True_1»)) [],Con (SOME (Short «True_1»)) [])]);
                (Pcon (SOME (Short «Conj»)) [Pvar «v14»; Pvar «v13»],Con (SOME (Short «Not»)) [Var (Short «v17»)]);
                (Pcon (SOME (Short «Disj»)) [Pvar «v16»; Pvar «v15»],Con (SOME (Short «Not»)) [Var (Short «v17»)]);
                (Pcon (SOME (Short «True_1»)) [],Con (SOME (Short «Not»)) [Var (Short «v17»)])]));
         (Pcon (SOME (Short «Conj»)) [Pvar «v22»; Pvar «v21»],
          Let (SOME «v20») (App Opapp [Var (Short «flat_pattern_simp_guard»); Var (Short «v22»)])
            (Let (SOME «v19») (App Opapp [Var (Short «flat_pattern_simp_guard»); Var (Short «v21»)])
               (If
                  (Log Orelse
                     (App Equality [Var (Short «v20»); Con (SOME (Short «Not»)) [Con (SOME (Short «True_1»)) []]])
                     (App Equality [Var (Short «v19»); Con (SOME (Short «Not»)) [Con (SOME (Short «True_1»)) []]]))
                  (Con (SOME (Short «Not»)) [Con (SOME (Short «True_1»)) []])
                  (If (App Equality [Var (Short «v20»); Con (SOME (Short «True_1»)) []]) (Var (Short «v19»))
                     (If (App Equality [Var (Short «v19»); Con (SOME (Short «True_1»)) []]) (Var (Short «v20»))
                        (Con (SOME (Short «Conj»)) [Var (Short «v20»); Var (Short «v19»)]))))));
         (Pcon (SOME (Short «Disj»)) [Pvar «v26»; Pvar «v25»],
          Let (SOME «v24») (App Opapp [Var (Short «flat_pattern_simp_guard»); Var (Short «v26»)])
            (Let (SOME «v23») (App Opapp [Var (Short «flat_pattern_simp_guard»); Var (Short «v25»)])
               (If
                  (Log Orelse (App Equality [Var (Short «v24»); Con (SOME (Short «True_1»)) []])
                     (App Equality [Var (Short «v23»); Con (SOME (Short «True_1»)) []]))
                  (Con (SOME (Short «True_1»)) [])
                  (If (App Equality [Var (Short «v24»); Con (SOME (Short «Not»)) [Con (SOME (Short «True_1»)) []]])
                     (Var (Short «v23»))
                     (If (App Equality [Var (Short «v23»); Con (SOME (Short «Not»)) [Con (SOME (Short «True_1»)) []]])
                        (Var (Short «v24»)) (Con (SOME (Short «Disj»)) [Var (Short «v24»); Var (Short «v23»)]))))));
         (Pcon (SOME (Short «True_1»)) [],Con (SOME (Short «True_1»)) [])])] «flat_pattern_simp_guard» -/
def flat_pattern_simp_guard_v : v :=
  Recclosure (merge_env from_cakeProg_env_183 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_simp_guard"), implode (lit "v27"),
        Mat (Ident («namespace».Short (implode (lit "v27"))))
          [(Pcon (some («namespace».Short (implode (lit "Postest"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "Postest"))))
                [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))]),
            (Pcon (some («namespace».Short (implode (lit "Not")))) [Pvar (implode (lit "v18"))],
              Let (some (implode (lit "v17")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "flat_pattern_simp_guard"))),
                    Ident («namespace».Short (implode (lit "v18")))])
                (Mat (Ident («namespace».Short (implode (lit "v17"))))
                  [(Pcon (some («namespace».Short (implode (lit "Postest"))))
                        [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                      Con (some («namespace».Short (implode (lit "Not"))))
                        [Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "Not")))) [Pvar (implode (lit "v12"))],
                      Mat (Ident («namespace».Short (implode (lit "v12"))))
                        [(Pcon (some («namespace».Short (implode (lit "Postest"))))
                              [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                            Con (some («namespace».Short (implode (lit "Postest"))))
                              [Ident («namespace».Short (implode (lit "v6"))),
                                Ident («namespace».Short (implode (lit "v5")))]),
                          (Pcon (some («namespace».Short (implode (lit "Not")))) [Pvar (implode (lit "v7"))],
                            Con (some («namespace».Short (implode (lit "Not"))))
                              [Ident («namespace».Short (implode (lit "v7")))]),
                          (Pcon (some («namespace».Short (implode (lit "Conj"))))
                              [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                            Con (some («namespace».Short (implode (lit "Conj"))))
                              [Ident («namespace».Short (implode (lit "v9"))),
                                Ident («namespace».Short (implode (lit "v8")))]),
                          (Pcon (some («namespace».Short (implode (lit "Disj"))))
                              [Pvar (implode (lit "v11")), Pvar (implode (lit "v10"))],
                            Con (some («namespace».Short (implode (lit "Disj"))))
                              [Ident («namespace».Short (implode (lit "v11"))),
                                Ident («namespace».Short (implode (lit "v10")))]),
                          (Pcon (some («namespace».Short (implode (lit "True_1")))) [],
                            Con (some («namespace».Short (implode (lit "True_1")))) [])]),
                    (Pcon (some («namespace».Short (implode (lit "Conj"))))
                        [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                      Con (some («namespace».Short (implode (lit "Not"))))
                        [Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "Disj"))))
                        [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                      Con (some («namespace».Short (implode (lit "Not"))))
                        [Ident («namespace».Short (implode (lit "v17")))]),
                    (Pcon (some («namespace».Short (implode (lit "True_1")))) [],
                      Con (some («namespace».Short (implode (lit "Not"))))
                        [Ident («namespace».Short (implode (lit "v17")))])])),
            (Pcon (some («namespace».Short (implode (lit "Conj"))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21"))],
              Let (some (implode (lit "v20")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "flat_pattern_simp_guard"))),
                    Ident («namespace».Short (implode (lit "v22")))])
                (Let (some (implode (lit "v19")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pattern_simp_guard"))),
                      Ident («namespace».Short (implode (lit "v21")))])
                  (ast.If
                    (Log Orelse
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v20"))),
                          Con (some («namespace».Short (implode (lit "Not"))))
                            [Con (some («namespace».Short (implode (lit "True_1")))) []]])
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v19"))),
                          Con (some («namespace».Short (implode (lit "Not"))))
                            [Con (some («namespace».Short (implode (lit "True_1")))) []]]))
                    (Con (some («namespace».Short (implode (lit "Not"))))
                      [Con (some («namespace».Short (implode (lit "True_1")))) []])
                    (ast.If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v20"))),
                          Con (some («namespace».Short (implode (lit "True_1")))) []])
                      (Ident («namespace».Short (implode (lit "v19"))))
                      (ast.If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v19"))),
                            Con (some («namespace».Short (implode (lit "True_1")))) []])
                        (Ident («namespace».Short (implode (lit "v20"))))
                        (Con (some («namespace».Short (implode (lit "Conj"))))
                          [Ident («namespace».Short (implode (lit "v20"))),
                            Ident («namespace».Short (implode (lit "v19")))])))))),
            (Pcon (some («namespace».Short (implode (lit "Disj"))))
                [Pvar (implode (lit "v26")), Pvar (implode (lit "v25"))],
              Let (some (implode (lit "v24")))
                (App Opapp
                  [Ident («namespace».Short (implode (lit "flat_pattern_simp_guard"))),
                    Ident («namespace».Short (implode (lit "v26")))])
                (Let (some (implode (lit "v23")))
                  (App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pattern_simp_guard"))),
                      Ident («namespace».Short (implode (lit "v25")))])
                  (ast.If
                    (Log Orelse
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v24"))),
                          Con (some («namespace».Short (implode (lit "True_1")))) []])
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v23"))),
                          Con (some («namespace».Short (implode (lit "True_1")))) []]))
                    (Con (some («namespace».Short (implode (lit "True_1")))) [])
                    (ast.If
                      (App Equality
                        [Ident («namespace».Short (implode (lit "v24"))),
                          Con (some («namespace».Short (implode (lit "Not"))))
                            [Con (some («namespace».Short (implode (lit "True_1")))) []]])
                      (Ident («namespace».Short (implode (lit "v23"))))
                      (ast.If
                        (App Equality
                          [Ident («namespace».Short (implode (lit "v23"))),
                            Con (some («namespace».Short (implode (lit "Not"))))
                              [Con (some («namespace».Short (implode (lit "True_1")))) []]])
                        (Ident («namespace».Short (implode (lit "v24"))))
                        (Con (some («namespace».Short (implode (lit "Disj"))))
                          [Ident («namespace».Short (implode (lit "v24"))),
                            Ident («namespace».Short (implode (lit "v23")))])))))),
            (Pcon (some («namespace».Short (implode (lit "True_1")))) [],
              Con (some («namespace».Short (implode (lit "True_1")))) [])])]
    (implode (lit "flat_pattern_simp_guard"))

/- HOL4: from_cakeProg_env_184 = write «flat_pattern_simp_guard» flat_pattern_simp_guard_v from_cakeProg_env_183 -/
def from_cakeProg_env_184 : sem_env v :=
  write (implode (lit "flat_pattern_simp_guard")) flat_pattern_simp_guard_v from_cakeProg_env_183

/- HOL4: flat_pattern_decode_test_v =
  Closure (merge_env from_cakeProg_env_184 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Fun «v4»
       (Fun «v6»
          (Mat (Var (Short «v4»))
             [(Pcon (SOME (Short «Tagleneq»)) [Pvar «v2»; Pvar «v1»],
               Con (SOME (Long «explorerProg» (Short «App»)))
                 [Var (Short «v5»);
                  Con (SOME (Long «explorerProg» (Short «Tagleneq»))) [Var (Short «v2»); Var (Short «v1»)];
                  Con (SOME (Short «::»)) [Var (Short «v6»); Con (SOME (Short «[]»)) []]]);
              (Pcon (SOME (Short «Liteq»)) [Pvar «v3»],
               Con (SOME (Long «explorerProg» (Short «App»)))
                 [Var (Short «v5»);
                  Con (SOME (Long «explorerProg» (Short «Src»))) [Con (SOME (Long «Ast» (Short «Equality»))) []];
                  Con (SOME (Short «::»))
                    [Var (Short «v6»);
                     Con (SOME (Short «::»))
                       [Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v5»); Var (Short «v3»)];
                        Con (SOME (Short «[]»)) []]]])]))) -/
def flat_pattern_decode_test_v : v :=
  Closure (merge_env from_cakeProg_env_184 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v4"))
      (Fun (implode (lit "v6"))
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon (some («namespace».Short (implode (lit "Tagleneq"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq")))))
                    [Ident («namespace».Short (implode (lit "v2"))), Ident («namespace».Short (implode (lit "v1")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Short (implode (lit "Liteq")))) [Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                    [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality")))))
                        []],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v6"))),
                      Con (some («namespace».Short (implode (lit "::"))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "Lit")))))
                            [Ident («namespace».Short (implode (lit "v5"))),
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "[]")))) []]]])])))

/- HOL4: from_cakeProg_env_185 = write «flat_pattern_decode_test» flat_pattern_decode_test_v from_cakeProg_env_184 -/
def from_cakeProg_env_185 : sem_env v :=
  write (implode (lit "flat_pattern_decode_test")) flat_pattern_decode_test_v from_cakeProg_env_184

/- HOL4: flat_pattern_decode_pos_v =
  Recclosure (merge_env from_cakeProg_env_185 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_decode_pos»,«v4»,
      Fun «v5»
        (Fun «v3»
           (Mat (Var (Short «v3»))
              [(Pcon (SOME (Short «Emptypos»)) [],Var (Short «v5»));
               (Pcon (SOME (Short «Pos»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp
                     [App Opapp [Var (Short «flat_pattern_decode_pos»); Var (Short «v4»)];
                      Con (SOME (Long «explorerProg» (Short «App»)))
                        [Var (Short «v4»); Con (SOME (Long «explorerProg» (Short «El»))) [Var (Short «v2»)];
                         Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]]; Var (Short «v1»)])])))]
    «flat_pattern_decode_pos» -/
def flat_pattern_decode_pos_v : v :=
  Recclosure (merge_env from_cakeProg_env_185 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_decode_pos"), implode (lit "v4"),
        Fun (implode (lit "v5"))
          (Fun (implode (lit "v3"))
            (Mat (Ident («namespace».Short (implode (lit "v3"))))
              [(Pcon (some («namespace».Short (implode (lit "Emptypos")))) [],
                  Ident («namespace».Short (implode (lit "v5")))),
                (Pcon (some («namespace».Short (implode (lit "Pos"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "flat_pattern_decode_pos"))),
                              Ident («namespace».Short (implode (lit "v4")))],
                          Con
                            (some
                              («namespace».Long (implode (lit "explorerProg"))
                                («namespace».Short (implode (lit "App")))))
                            [Ident («namespace».Short (implode (lit "v4"))),
                              Con
                                (some
                                  («namespace».Long (implode (lit "explorerProg"))
                                    («namespace».Short (implode (lit "El")))))
                                [Ident («namespace».Short (implode (lit "v2")))],
                              Con (some («namespace».Short (implode (lit "::"))))
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "[]")))) []]]],
                      Ident («namespace».Short (implode (lit "v1")))])])))]
    (implode (lit "flat_pattern_decode_pos"))

/- HOL4: from_cakeProg_env_186 = write «flat_pattern_decode_pos» flat_pattern_decode_pos_v from_cakeProg_env_185 -/
def from_cakeProg_env_186 : sem_env v :=
  write (implode (lit "flat_pattern_decode_pos")) flat_pattern_decode_pos_v from_cakeProg_env_185

/- HOL4: flat_pattern_decode_guard_v =
  Recclosure (merge_env from_cakeProg_env_186 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_decode_guard»,«v10»,
      Fun «v8»
        (Fun «v9»
           (Mat (Var (Short «v9»))
              [(Pcon (SOME (Short «Postest»)) [Pvar «v2»; Pvar «v1»],
                App Opapp
                  [App Opapp [App Opapp [Var (Short «flat_pattern_decode_test»); Var (Short «v10»)]; Var (Short «v1»)];
                   App Opapp
                     [App Opapp [App Opapp [Var (Short «flat_pattern_decode_pos»); Var (Short «v10»)]; Var (Short «v8»)];
                      Var (Short «v2»)]]);
               (Pcon (SOME (Short «Not»)) [Pvar «v3»],
                Con (SOME (Long «explorerProg» (Short «App»)))
                  [Var (Short «v10»);
                   Con (SOME (Long «explorerProg» (Short «Src»))) [Con (SOME (Long «Ast» (Short «Equality»))) []];
                   Con (SOME (Short «::»))
                     [App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «flat_pattern_decode_guard»); Var (Short «v10»)]; Var (Short «v8»)];
                         Var (Short «v3»)];
                      Con (SOME (Short «::»))
                        [App Opapp
                           [App Opapp [Var (Short «flatlang_bool»); Var (Short «v10»)];
                            App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]; Con (SOME (Short «[]»)) []]]]);
               (Pcon (SOME (Short «Conj»)) [Pvar «v5»; Pvar «v4»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «flatlang_smartif»); Var (Short «v10»)];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «flat_pattern_decode_guard»); Var (Short «v10»)]; Var (Short «v8»)];
                            Var (Short «v5»)]];
                      App Opapp
                        [App Opapp
                           [App Opapp [Var (Short «flat_pattern_decode_guard»); Var (Short «v10»)]; Var (Short «v8»)];
                         Var (Short «v4»)]];
                   App Opapp
                     [App Opapp [Var (Short «flatlang_bool»); Var (Short «v10»)];
                      App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]]);
               (Pcon (SOME (Short «Disj»)) [Pvar «v7»; Pvar «v6»],
                App Opapp
                  [App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «flatlang_smartif»); Var (Short «v10»)];
                         App Opapp
                           [App Opapp
                              [App Opapp [Var (Short «flat_pattern_decode_guard»); Var (Short «v10»)]; Var (Short «v8»)];
                            Var (Short «v7»)]];
                      App Opapp
                        [App Opapp [Var (Short «flatlang_bool»); Var (Short «v10»)];
                         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]]];
                   App Opapp
                     [App Opapp
                        [App Opapp [Var (Short «flat_pattern_decode_guard»); Var (Short «v10»)]; Var (Short «v8»)];
                      Var (Short «v6»)]]);
               (Pcon (SOME (Short «True_1»)) [],
                App Opapp
                  [App Opapp [Var (Short «flatlang_bool»); Var (Short «v10»)];
                   App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]])])))] «flat_pattern_decode_guard» -/
def flat_pattern_decode_guard_v : v :=
  Recclosure (merge_env from_cakeProg_env_186 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_decode_guard"), implode (lit "v10"),
        Fun (implode (lit "v8"))
          (Fun (implode (lit "v9"))
            (Mat (Ident («namespace».Short (implode (lit "v9"))))
              [(Pcon (some («namespace».Short (implode (lit "Postest"))))
                    [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "flat_pattern_decode_test"))),
                              Ident («namespace».Short (implode (lit "v10")))],
                          Ident («namespace».Short (implode (lit "v1")))],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flat_pattern_decode_pos"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v8")))],
                          Ident («namespace».Short (implode (lit "v2")))]]),
                (Pcon (some («namespace».Short (implode (lit "Not")))) [Pvar (implode (lit "v3"))],
                  Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                    [Ident («namespace».Short (implode (lit "v10"))),
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                        [Con
                            (some
                              («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Equality")))))
                            []],
                      Con (some («namespace».Short (implode (lit "::"))))
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "flat_pattern_decode_guard"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v3")))],
                          Con (some («namespace».Short (implode (lit "::"))))
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  App (Test (Compare Lt) IntT)
                                    [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]],
                              Con (some («namespace».Short (implode (lit "[]")))) []]]]),
                (Pcon (some («namespace».Short (implode (lit "Conj"))))
                    [Pvar (implode (lit "v5")), Pvar (implode (lit "v4"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flatlang_smartif"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_pattern_decode_guard"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v5")))]],
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "flat_pattern_decode_guard"))),
                                      Ident («namespace».Short (implode (lit "v10")))],
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v4")))]],
                      App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                              Ident («namespace».Short (implode (lit "v10")))],
                          App (Test (Compare Lt) IntT)
                            [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]]),
                (Pcon (some («namespace».Short (implode (lit "Disj"))))
                    [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                  App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flatlang_smartif"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              App Opapp
                                [App Opapp
                                    [App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_pattern_decode_guard"))),
                                          Ident («namespace».Short (implode (lit "v10")))],
                                      Ident («namespace».Short (implode (lit "v8")))],
                                  Ident («namespace».Short (implode (lit "v7")))]],
                          App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              App (Test (Compare Leq) IntT)
                                [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]]],
                      App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident («namespace».Short (implode (lit "flat_pattern_decode_guard"))),
                                  Ident («namespace».Short (implode (lit "v10")))],
                              Ident («namespace».Short (implode (lit "v8")))],
                          Ident («namespace».Short (implode (lit "v6")))]]),
                (Pcon (some («namespace».Short (implode (lit "True_1")))) [],
                  App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flatlang_bool"))),
                          Ident («namespace».Short (implode (lit "v10")))],
                      App (Test (Compare Leq) IntT)
                        [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]])])))]
    (implode (lit "flat_pattern_decode_guard"))

/- HOL4: from_cakeProg_env_187 = write «flat_pattern_decode_guard» flat_pattern_decode_guard_v from_cakeProg_env_186 -/
def from_cakeProg_env_187 : sem_env v :=
  write (implode (lit "flat_pattern_decode_guard")) flat_pattern_decode_guard_v from_cakeProg_env_186

/- HOL4: flat_pattern_decode_dtree_v =
  Recclosure (merge_env from_cakeProg_env_187 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_decode_dtree»,«v11»,
      Fun «v13»
        (Fun «v12»
           (Fun «v9»
              (Fun «v10»
                 (Mat (Var (Short «v10»))
                    [(Pcon (SOME (Short «Leaf»)) [Pvar «v2»],
                      Mat (App Opapp [App Opapp [Var (Short «sptree_lookup»); Var (Short «v2»)]; Var (Short «v13»)])
                        [(Pcon (SOME (Short «None»)) [],Var (Short «v9»));
                         (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))]);
                     (Pcon (SOME (Short «Fail_2»)) [],Var (Short «v9»));
                     (Pcon (SOME (Short «Typefail»)) [],
                      Con (SOME (Long «explorerProg» (Short «Var_local»)))
                        [Var (Short «v11»); Lit (StrLit «impossible-case»)]);
                     (Pcon (SOME (Short «If»)) [Pvar «v8»; Pvar «v7»; Pvar «v6»],
                      Let (SOME «v5») (App Opapp [Var (Short «flat_pattern_simp_guard»); Var (Short «v8»)])
                        (Let (SOME «v4»)
                           (App Opapp
                              [App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp [Var (Short «flat_pattern_decode_dtree»); Var (Short «v11»)];
                                        Var (Short «v13»)]; Var (Short «v12»)]; Var (Short «v9»)]; Var (Short «v7»)])
                           (Let (SOME «v3»)
                              (App Opapp
                                 [App Opapp
                                    [App Opapp
                                       [App Opapp
                                          [App Opapp [Var (Short «flat_pattern_decode_dtree»); Var (Short «v11»)];
                                           Var (Short «v13»)]; Var (Short «v12»)]; Var (Short «v9»)]; Var (Short «v6»)])
                              (If (App Equality [Var (Short «v5»); Con (SOME (Short «True_1»)) []]) (Var (Short «v4»))
                                 (If
                                    (App Equality
                                       [Var (Short «v5»); Con (SOME (Short «Not»)) [Con (SOME (Short «True_1»)) []]])
                                    (Var (Short «v3»))
                                    (App Opapp
                                       [App Opapp
                                          [App Opapp
                                             [App Opapp [Var (Short «flatlang_smartif»); Var (Short «v11»)];
                                              App Opapp
                                                [App Opapp
                                                   [App Opapp
                                                      [Var (Short «flat_pattern_decode_guard»); Var (Short «v11»)];
                                                    Var (Short «v12»)]; Var (Short «v5»)]]; Var (Short «v4»)];
                                        Var (Short «v3»)]))))))])))))] «flat_pattern_decode_dtree» -/
def flat_pattern_decode_dtree_v : v :=
  Recclosure (merge_env from_cakeProg_env_187 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_decode_dtree"), implode (lit "v11"),
        Fun (implode (lit "v13"))
          (Fun (implode (lit "v12"))
            (Fun (implode (lit "v9"))
              (Fun (implode (lit "v10"))
                (Mat (Ident («namespace».Short (implode (lit "v10"))))
                  [(Pcon (some («namespace».Short (implode (lit "Leaf")))) [Pvar (implode (lit "v2"))],
                      Mat
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                                Ident («namespace».Short (implode (lit "v2")))],
                            Ident («namespace».Short (implode (lit "v13")))])
                        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                            Ident («namespace».Short (implode (lit "v9")))),
                          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                            Ident («namespace».Short (implode (lit "v1"))))]),
                    (Pcon (some («namespace».Short (implode (lit "Fail_2")))) [],
                      Ident («namespace».Short (implode (lit "v9")))),
                    (Pcon (some («namespace».Short (implode (lit "Typefail")))) [],
                      Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "Var_local")))))
                        [Ident («namespace».Short (implode (lit "v11"))),
                          ast.Lit (StrLit (implode (lit "impossible-case")))]),
                    (Pcon (some («namespace».Short (implode (lit "If"))))
                        [Pvar (implode (lit "v8")), Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                      Let (some (implode (lit "v5")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "flat_pattern_simp_guard"))),
                            Ident («namespace».Short (implode (lit "v8")))])
                        (Let (some (implode (lit "v4")))
                          (App Opapp
                            [App Opapp
                                [App Opapp
                                    [App Opapp
                                        [App Opapp
                                            [Ident («namespace».Short (implode (lit "flat_pattern_decode_dtree"))),
                                              Ident («namespace».Short (implode (lit "v11")))],
                                          Ident («namespace».Short (implode (lit "v13")))],
                                      Ident («namespace».Short (implode (lit "v12")))],
                                  Ident («namespace».Short (implode (lit "v9")))],
                              Ident («namespace».Short (implode (lit "v7")))])
                          (Let (some (implode (lit "v3")))
                            (App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_pattern_decode_dtree"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            Ident («namespace».Short (implode (lit "v13")))],
                                        Ident («namespace».Short (implode (lit "v12")))],
                                    Ident («namespace».Short (implode (lit "v9")))],
                                Ident («namespace».Short (implode (lit "v6")))])
                            (ast.If
                              (App Equality
                                [Ident («namespace».Short (implode (lit "v5"))),
                                  Con (some («namespace».Short (implode (lit "True_1")))) []])
                              (Ident («namespace».Short (implode (lit "v4"))))
                              (ast.If
                                (App Equality
                                  [Ident («namespace».Short (implode (lit "v5"))),
                                    Con (some («namespace».Short (implode (lit "Not"))))
                                      [Con (some («namespace».Short (implode (lit "True_1")))) []]])
                                (Ident («namespace».Short (implode (lit "v3"))))
                                (App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flatlang_smartif"))),
                                                Ident («namespace».Short (implode (lit "v11")))],
                                            App Opapp
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_pattern_decode_guard"))),
                                                        Ident («namespace».Short (implode (lit "v11")))],
                                                    Ident («namespace».Short (implode (lit "v12")))],
                                                Ident («namespace».Short (implode (lit "v5")))]],
                                        Ident («namespace».Short (implode (lit "v4")))],
                                    Ident («namespace».Short (implode (lit "v3")))]))))))])))))]
    (implode (lit "flat_pattern_decode_dtree"))

/- HOL4: from_cakeProg_env_188 = write «flat_pattern_decode_dtree» flat_pattern_decode_dtree_v from_cakeProg_env_187 -/
def from_cakeProg_env_188 : sem_env v :=
  write (implode (lit "flat_pattern_decode_dtree")) flat_pattern_decode_dtree_v from_cakeProg_env_187

/- HOL4: flat_pattern_compile_pats_v =
  Closure (merge_env from_cakeProg_env_188 (merge_env from_flatProg_env_54 init_env)) «v13»
    (Fun «v9»
       (Fun «v11»
          (Fun «v8»
             (Fun «v12»
                (Fun «v14»
                   (Fun «v10»
                      (Let (SOME «v7»)
                         (App Opapp
                            [App Opapp
                               [Var (Long «List» (Short «map»));
                                App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «flat_pattern_compile_pat_rhs»); Var (Short «v11»)];
                                      Var (Short «v8»)]; Var (Short «v12»)]]; Var (Short «v10»)])
                         (If (Var (Short «v9»))
                            (App Opapp
                               [App Opapp
                                  [App Opapp
                                     [App Opapp [Var (Short «flat_pattern_naive_pattern_matches»); Var (Short «v11»)];
                                      Var (Short «v12»)];
                                   App Opapp
                                     [Var (Long «List» (Short «zip»));
                                      Con NONE
                                        [App Opapp
                                           [App Opapp [Var (Long «List» (Short «map»)); Var (Short «fst»)];
                                            Var (Short «v10»)]; Var (Short «v7»)]]]; Var (Short «v14»)])
                            (Let (SOME «v2»)
                               (App Opapp
                                  [App Opapp
                                     [Var (Long «List» (Short «mapi»));
                                      Fun «v6»
                                        (Fun «v5»
                                           (Mat (Var (Short «v5»))
                                              [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                                Con NONE
                                                  [App Opapp [Var (Short «flat_pattern_encode_pat»); Var (Short «v4»)];
                                                   Var (Short «v6»)])]))]; Var (Short «v10»)])
                               (Let (SOME «v1») (App Opapp [Var (Short «pattern_comp_comp»); Var (Short «v2»)])
                                  (App Opapp
                                     [App Opapp
                                        [App Opapp
                                           [App Opapp
                                              [App Opapp [Var (Short «flat_pattern_decode_dtree»); Var (Short «v11»)];
                                               App Opapp
                                                 [Var (Long «from_closProg» (Short «sptree_fromlist_1»));
                                                  Var (Short «v7»)]]; Var (Short «v12»)]; Var (Short «v14»)];
                                      Var (Short «v1»)]))))))))))) -/
def flat_pattern_compile_pats_v : v :=
  Closure (merge_env from_cakeProg_env_188 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v13"))
    (Fun (implode (lit "v9"))
      (Fun (implode (lit "v11"))
        (Fun (implode (lit "v8"))
          (Fun (implode (lit "v12"))
            (Fun (implode (lit "v14"))
              (Fun (implode (lit "v10"))
                (Let (some (implode (lit "v7")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "flat_pattern_compile_pat_rhs"))),
                                      Ident («namespace».Short (implode (lit "v11")))],
                                  Ident («namespace».Short (implode (lit "v8")))],
                              Ident («namespace».Short (implode (lit "v12")))]],
                      Ident («namespace».Short (implode (lit "v10")))])
                  (ast.If (Ident («namespace».Short (implode (lit "v9"))))
                    (App Opapp
                      [App Opapp
                          [App Opapp
                              [App Opapp
                                  [Ident («namespace».Short (implode (lit "flat_pattern_naive_pattern_matches"))),
                                    Ident («namespace».Short (implode (lit "v11")))],
                                Ident («namespace».Short (implode (lit "v12")))],
                            App Opapp
                              [Ident
                                  («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "zip")))),
                                Con none
                                  [App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "map")))),
                                            Ident («namespace».Short (implode (lit "fst")))],
                                        Ident («namespace».Short (implode (lit "v10")))],
                                    Ident («namespace».Short (implode (lit "v7")))]]],
                        Ident («namespace».Short (implode (lit "v14")))])
                    (Let (some (implode (lit "v2")))
                      (App Opapp
                        [App Opapp
                            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "mapi")))),
                              Fun (implode (lit "v6"))
                                (Fun (implode (lit "v5"))
                                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                        Con none
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_pattern_encode_pat"))),
                                                Ident («namespace».Short (implode (lit "v4")))],
                                            Ident («namespace».Short (implode (lit "v6")))])]))],
                          Ident («namespace».Short (implode (lit "v10")))])
                      (Let (some (implode (lit "v1")))
                        (App Opapp
                          [Ident («namespace».Short (implode (lit "pattern_comp_comp"))),
                            Ident («namespace».Short (implode (lit "v2")))])
                        (App Opapp
                          [App Opapp
                              [App Opapp
                                  [App Opapp
                                      [App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_pattern_decode_dtree"))),
                                            Ident («namespace».Short (implode (lit "v11")))],
                                        App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "from_closProg"))
                                                («namespace».Short (implode (lit "sptree_fromlist_1")))),
                                            Ident («namespace».Short (implode (lit "v7")))]],
                                    Ident («namespace».Short (implode (lit "v12")))],
                                Ident («namespace».Short (implode (lit "v14")))],
                            Ident («namespace».Short (implode (lit "v1")))])))))))))))

/- HOL4: from_cakeProg_env_189 = write «flat_pattern_compile_pats» flat_pattern_compile_pats_v from_cakeProg_env_188 -/
def from_cakeProg_env_189 : sem_env v :=
  write (implode (lit "flat_pattern_compile_pats")) flat_pattern_compile_pats_v from_cakeProg_env_188

/- HOL4: flat_pattern_op_sets_globals_v =
  Closure (merge_env from_cakeProg_env_189 (merge_env from_flatProg_env_54 init_env)) «v9»
    (Mat (Var (Short «v9»))
       [(Pcon (SOME (Long «explorerProg» (Short «Src»))) [Pvar «v1»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Globalvaralloc»))) [Pvar «v2»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Globalvarinit»))) [Pvar «v3»],
         App (Test (Compare Leq) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Globalvarlookup»))) [Pvar «v4»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Tagleneq»))) [Pvar «v6»; Pvar «v5»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Leneq»))) [Pvar «v7»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «El»))) [Pvar «v8»],
         App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]);
        (Pcon (SOME (Long «explorerProg» (Short «Id»))) [],App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)])]) -/
def flat_pattern_op_sets_globals_v : v :=
  Closure (merge_env from_cakeProg_env_189 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v9"))
    (Mat (Ident («namespace».Short (implode (lit "v9"))))
      [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
            [Pvar (implode (lit "v1"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon
            (some
              («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globalvaralloc")))))
            [Pvar (implode (lit "v2"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon
            (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globalvarinit")))))
            [Pvar (implode (lit "v3"))],
          App (Test (Compare Leq) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon
            (some
              («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Globalvarlookup")))))
            [Pvar (implode (lit "v4"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tagleneq")))))
            [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Leneq")))))
            [Pvar (implode (lit "v7"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "El")))))
            [Pvar (implode (lit "v8"))],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))]),
        (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Id"))))) [],
          App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))])])

/- HOL4: from_cakeProg_env_190 =
  write «flat_pattern_op_sets_globals» flat_pattern_op_sets_globals_v from_cakeProg_env_189 -/
def from_cakeProg_env_190 : sem_env v :=
  write (implode (lit "flat_pattern_op_sets_globals")) flat_pattern_op_sets_globals_v from_cakeProg_env_189

/-- HOL4 introduces this constant by its property alone (`new_specification`). -/
def backend_common_bind_tag_v : v := (HOL.Aux.specPick fun x => NUM bind_tag x ∧
  ∀ (refs : List (store_v v)) (po : Nat → Nat → Prop),
    ∃ refs' po',
      eval_rel (build_state refs po) (merge_env from_cakeProg_env_190 (merge_env from_flatProg_env_54 init_env))
          (ast.Lit (IntLit (int_of_num 0))) (build_state (APPEND refs refs') po') x ∧
        (no_change_refs (ast.Lit (IntLit (int_of_num 0))) → refs' = [])).val

/- HOL4: from_cakeProg_env_191 = write «backend_common_bind_tag» backend_common_bind_tag_v from_cakeProg_env_190 -/
def from_cakeProg_env_191 : sem_env v :=
  write (implode (lit "backend_common_bind_tag")) backend_common_bind_tag_v from_cakeProg_env_190

/- HOL4: flat_pattern_max_dec_name_v =
  Recclosure (merge_env from_cakeProg_env_191 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_max_dec_name»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Lit (IntLit 0));
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App Opapp
            [App Opapp [Var (Short «max»); App Opapp [Var (Short «flat_pattern_dec_name_to_num»); Var (Short «v2»)]];
             App Opapp [Var (Short «flat_pattern_max_dec_name»); Var (Short «v1»)]])])] «flat_pattern_max_dec_name» -/
def flat_pattern_max_dec_name_v : v :=
  Recclosure (merge_env from_cakeProg_env_191 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_max_dec_name"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [], ast.Lit (IntLit (int_of_num 0))),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "max"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_dec_name_to_num"))),
                          Ident («namespace».Short (implode (lit "v2")))]],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pattern_max_dec_name"))),
                      Ident («namespace».Short (implode (lit "v1")))]])])]
    (implode (lit "flat_pattern_max_dec_name"))

/- HOL4: from_cakeProg_env_192 = write «flat_pattern_max_dec_name» flat_pattern_max_dec_name_v from_cakeProg_env_191 -/
def from_cakeProg_env_192 : sem_env v :=
  write (implode (lit "flat_pattern_max_dec_name")) flat_pattern_max_dec_name_v from_cakeProg_env_191

/- HOL4: flatlang_pat_bindings_v =
  Recclosure (merge_env from_cakeProg_env_192 (merge_env from_flatProg_env_54 init_env))
    [(«flatlang_pat_bindings»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Long «explorerProg» (Short «Pany»))) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «explorerProg» (Short «Pvar»))) [Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Long «explorerProg» (Short «Plit»))) [Pvar «v2»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «explorerProg» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
          App Opapp [Var (Short «flatlang_pats_bindings»); Var (Short «v3»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Pas»))) [Pvar «v6»; Pvar «v5»],
          App ListAppend
            [App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v6»)];
             Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «Pref»))) [Pvar «v7»],
          App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v7»)])]);
     («flatlang_pats_bindings»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «flatlang_pats_bindings»); Var (Short «v1»)];
             App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v2»)]])])] «flatlang_pat_bindings» -/
def flatlang_pat_bindings_v : v :=
  Recclosure (merge_env from_cakeProg_env_192 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flatlang_pat_bindings"), implode (lit "v8"),
        Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pany"))))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flatlang_pats_bindings"))),
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v5"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v7"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                  Ident («namespace».Short (implode (lit "v7")))])]),
      (implode (lit "flatlang_pats_bindings"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flatlang_pats_bindings"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "flatlang_pat_bindings"))

/- HOL4: flatlang_pats_bindings_v =
  Recclosure (merge_env from_cakeProg_env_192 (merge_env from_flatProg_env_54 init_env))
    [(«flatlang_pat_bindings»,«v8»,
      Mat (Var (Short «v8»))
        [(Pcon (SOME (Long «explorerProg» (Short «Pany»))) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «explorerProg» (Short «Pvar»))) [Pvar «v1»],
          Con (SOME (Short «::»)) [Var (Short «v1»); Con (SOME (Short «[]»)) []]);
         (Pcon (SOME (Long «explorerProg» (Short «Plit»))) [Pvar «v2»],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Long «explorerProg» (Short «Pcon»))) [Pvar «v4»; Pvar «v3»],
          App Opapp [Var (Short «flatlang_pats_bindings»); Var (Short «v3»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Pas»))) [Pvar «v6»; Pvar «v5»],
          App ListAppend
            [App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v6»)];
             Con (SOME (Short «::»)) [Var (Short «v5»); Con (SOME (Short «[]»)) []]]);
         (Pcon (SOME (Long «explorerProg» (Short «Pref»))) [Pvar «v7»],
          App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v7»)])]);
     («flatlang_pats_bindings»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          App ListAppend
            [App Opapp [Var (Short «flatlang_pats_bindings»); Var (Short «v1»)];
             App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v2»)]])])] «flatlang_pats_bindings» -/
def flatlang_pats_bindings_v : v :=
  Recclosure (merge_env from_cakeProg_env_192 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flatlang_pat_bindings"), implode (lit "v8"),
        Mat (Ident («namespace».Short (implode (lit "v8"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pany"))))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pvar")))))
                [Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [Ident («namespace».Short (implode (lit "v1"))),
                  Con (some («namespace».Short (implode (lit "[]")))) []]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Plit")))))
                [Pvar (implode (lit "v2"))],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pcon")))))
                [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flatlang_pats_bindings"))),
                  Ident («namespace».Short (implode (lit "v3")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pas")))))
                [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [Ident («namespace».Short (implode (lit "v5"))),
                      Con (some («namespace».Short (implode (lit "[]")))) []]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Pref")))))
                [Pvar (implode (lit "v7"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                  Ident («namespace».Short (implode (lit "v7")))])]),
      (implode (lit "flatlang_pats_bindings"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              App ListAppend
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flatlang_pats_bindings"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                      Ident («namespace».Short (implode (lit "v2")))]])])]
    (implode (lit "flatlang_pats_bindings"))

/- HOL4: from_cakeProg_env_193 =
  write «flatlang_pat_bindings» flatlang_pat_bindings_v
    (write «flatlang_pats_bindings» flatlang_pats_bindings_v from_cakeProg_env_192) -/
def from_cakeProg_env_193 : sem_env v :=
  write (implode (lit "flatlang_pat_bindings")) flatlang_pat_bindings_v
    (write (implode (lit "flatlang_pats_bindings")) flatlang_pats_bindings_v from_cakeProg_env_192)

/- HOL4: flat_pattern_compile_exp_v =
  Recclosure (merge_env from_cakeProg_env_193 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_compile_exp»,«v158»,
      Fun «v159»
        (Mat (Var (Short «v159»))
           [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v7»; Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v6»)])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Var (Short «v4»);
                           Con NONE
                             [Var (Short «v2»);
                              Con (SOME (Long «explorerProg» (Short «Raise»))) [Var (Short «v7»); Var (Short «v1»)]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
             Let (SOME «v22»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v24»)])
               (Mat (Var (Short «v22»))
                  [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                    Mat (Var (Short «v20»))
                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                        Let (SOME «v17»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v158»)];
                              Var (Short «v23»)])
                          (Mat (Var (Short «v17»))
                             [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                               Mat (Var (Short «v15»))
                                 [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                   Let (SOME «v12»)
                                     (App (Arith Add IntT)
                                        [App Opapp [App Opapp [Var (Short «max»); Var (Short «v21»)]; Var (Short «v16»)];
                                         Lit (IntLit 2)])
                                     (Let (SOME «v11»)
                                        (App Opapp [Var (Short «flat_pattern_enc_num_to_name»); Var (Short «v12»)])
                                        (Let (SOME «v10»)
                                           (Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                              [Var (Short «v25»); Var (Short «v11»)])
                                           (Let (SOME «v9»)
                                              (Con (SOME (Long «explorerProg» (Short «Raise»)))
                                                 [Var (Short «v25»); Var (Short «v10»)])
                                              (Let (SOME «v8»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «flat_pattern_compile_pats»);
                                                                       Var (Short «v158»)]; Var (Short «v14»)];
                                                                 Var (Short «v25»)]; Var (Short «v12»)];
                                                           Var (Short «v10»)]; Var (Short «v9»)]; Var (Short «v13»)])
                                                 (Con NONE
                                                    [Var (Short «v12»);
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v19»)) (Var (Short «v14»));
                                                        Con (SOME (Long «explorerProg» (Short «Handle»)))
                                                          [Var (Short «v25»); Var (Short «v18»);
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Con (SOME (Long «explorerProg» (Short «Pvar»)))
                                                                   [Var (Short «v11»)]; Var (Short «v8»)];
                                                              Con (SOME (Short «[]»)) []]]]]))))))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v27»; Pvar «v26»],
             Con NONE
               [Lit (IntLit 0);
                Con NONE
                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                   Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v27»); Var (Short «v26»)]]]);
            (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
             Let (SOME «v32»)
               (App Opapp
                  [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v158»)];
                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v33»)]])
               (Mat (Var (Short «v32»))
                  [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                    Mat (Var (Short «v30»))
                      [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                        Con NONE
                          [Var (Short «v31»);
                           Con NONE
                             [Var (Short «v29»);
                              Con (SOME (Long «explorerProg» (Short «Con»)))
                                [Var (Short «v35»); Var (Short «v34»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v28»)]]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v37»; Pvar «v36»],
             Con NONE
               [App Opapp [Var (Short «flat_pattern_dec_name_to_num»); Var (Short «v36»)];
                Con NONE
                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                   Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v37»); Var (Short «v36»)]]]);
            (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v45»; Pvar «v44»; Pvar «v43»],
             Let (SOME «v42»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v43»)])
               (Mat (Var (Short «v42»))
                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                    Mat (Var (Short «v40»))
                      [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                        Con NONE
                          [Var (Short «v41»);
                           Con NONE
                             [Var (Short «v39»);
                              Con (SOME (Long «explorerProg» (Short «Fun»)))
                                [Var (Short «v45»); Var (Short «v44»); Var (Short «v38»)]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v53»; Pvar «v52»; Pvar «v51»],
             Let (SOME «v50»)
               (App Opapp
                  [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v158»)];
                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v51»)]])
               (Mat (Var (Short «v50»))
                  [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                    Mat (Var (Short «v48»))
                      [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                        Con NONE
                          [Var (Short «v49»);
                           Con NONE
                             [Log Orelse (Var (Short «v47»))
                                (App Opapp [Var (Short «flat_pattern_op_sets_globals»); Var (Short «v52»)]);
                              Con (SOME (Long «explorerProg» (Short «App»)))
                                [Var (Short «v53»); Var (Short «v52»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v46»)]]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»],
             Let (SOME «v68»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v71»)])
               (Mat (Var (Short «v68»))
                  [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                    Mat (Var (Short «v66»))
                      [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                        Let (SOME «v63»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v70»)])
                          (Mat (Var (Short «v63»))
                             [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                               Mat (Var (Short «v61»))
                                 [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                                   Let (SOME «v58»)
                                     (App Opapp
                                        [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                                         Var (Short «v69»)])
                                     (Mat (Var (Short «v58»))
                                        [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                                          Mat (Var (Short «v56»))
                                            [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                                              Con NONE
                                                [App Opapp
                                                   [App Opapp [Var (Short «max»); Var (Short «v67»)];
                                                    App Opapp
                                                      [App Opapp [Var (Short «max»); Var (Short «v62»)];
                                                       Var (Short «v57»)]];
                                                 Con NONE
                                                   [Log Orelse (Var (Short «v65»))
                                                      (Log Orelse (Var (Short «v60»)) (Var (Short «v55»)));
                                                    App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «flatlang_smartif»); Var (Short «v72»)];
                                                             Var (Short «v64»)]; Var (Short «v59»)]; Var (Short «v54»)]]])])]))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v90»; Pvar «v89»; Pvar «v88»],
             Let (SOME «v87»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v89»)])
               (Mat (Var (Short «v87»))
                  [(Pcon NONE [Pvar «v86»; Pvar «v85»],
                    Mat (Var (Short «v85»))
                      [(Pcon NONE [Pvar «v84»; Pvar «v83»],
                        Let (SOME «v82»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v158»)];
                              Var (Short «v88»)])
                          (Mat (Var (Short «v82»))
                             [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                               Mat (Var (Short «v80»))
                                 [(Pcon NONE [Pvar «v79»; Pvar «v78»],
                                   Let (SOME «v77»)
                                     (App (Arith Add IntT)
                                        [App Opapp [App Opapp [Var (Short «max»); Var (Short «v86»)]; Var (Short «v81»)];
                                         Lit (IntLit 2)])
                                     (Let (SOME «v76»)
                                        (App Opapp [Var (Short «flat_pattern_enc_num_to_name»); Var (Short «v77»)])
                                        (Let (SOME «v75»)
                                           (Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                              [Var (Short «v90»); Var (Short «v76»)])
                                           (Let (SOME «v74»)
                                              (Con (SOME (Long «explorerProg» (Short «Raise»)))
                                                 [Var (Short «v90»);
                                                  Con (SOME (Long «explorerProg» (Short «Con»)))
                                                    [Var (Short «v90»);
                                                     Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Var (Short «backend_common_bind_tag»);
                                                           Con (SOME (Short «None»)) []]]; Con (SOME (Short «[]»)) []]])
                                              (Let (SOME «v73»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «flat_pattern_compile_pats»);
                                                                       Var (Short «v158»)]; Var (Short «v79»)];
                                                                 Var (Short «v90»)]; Var (Short «v77»)];
                                                           Var (Short «v75»)]; Var (Short «v74»)]; Var (Short «v78»)])
                                                 (Con NONE
                                                    [Var (Short «v77»);
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v84»)) (Var (Short «v79»));
                                                        Con (SOME (Long «explorerProg» (Short «Let»)))
                                                          [Var (Short «v90»);
                                                           Con (SOME (Short «Some»)) [Var (Short «v76»)];
                                                           Var (Short «v83»); Var (Short «v73»)]]]))))))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v106»; Pvar «v105»; Pvar «v104»; Pvar «v103»],
             Let (SOME «v102»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v104»)])
               (Mat (Var (Short «v102»))
                  [(Pcon NONE [Pvar «v101»; Pvar «v100»],
                    Mat (Var (Short «v100»))
                      [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                        Let (SOME «v97»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                              Var (Short «v103»)])
                          (Mat (Var (Short «v97»))
                             [(Pcon NONE [Pvar «v96»; Pvar «v95»],
                               Mat (Var (Short «v95»))
                                 [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                                   Let (SOME «v91»)
                                     (Mat (Var (Short «v105»))
                                        [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                                         (Pcon (SOME (Short «Some»)) [Pvar «v92»],
                                          App Opapp [Var (Short «flat_pattern_dec_name_to_num»); Var (Short «v92»)])])
                                     (Con NONE
                                        [App Opapp
                                           [App Opapp [Var (Short «max»); Var (Short «v101»)];
                                            App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v96»)]; Var (Short «v91»)]];
                                         Con NONE
                                           [Log Orelse (Var (Short «v99»)) (Var (Short «v94»));
                                            Con (SOME (Long «explorerProg» (Short «Let»)))
                                              [Var (Short «v106»); Var (Short «v105»); Var (Short «v98»);
                                               Var (Short «v93»)]]]))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v150»; Pvar «v149»; Pvar «v148»],
             Let (SOME «v142»)
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v147»
                        (Mat (Var (Short «v147»))
                           [(Pcon NONE [Pvar «v146»; Pvar «v145»],
                             Mat (Var (Short «v145»))
                               [(Pcon NONE [Pvar «v144»; Pvar «v143»],
                                 Con NONE
                                   [Var (Short «v146»);
                                    Con NONE
                                      [Var (Short «v144»);
                                       App Opapp
                                         [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                                          Var (Short «v143»)]]])])])]; Var (Short «v149»)])
               (Let (SOME «v141»)
                  (App Opapp
                     [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v148»)])
                  (Mat (Var (Short «v141»))
                     [(Pcon NONE [Pvar «v140»; Pvar «v139»],
                       Mat (Var (Short «v139»))
                         [(Pcon NONE [Pvar «v138»; Pvar «v137»],
                           Let (SOME «v127»)
                             (App Opapp
                                [Var (Long «from_wordProg» (Short «rich_list_max_list»));
                                 App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «map»));
                                       Fun «v136»
                                         (Mat (Var (Short «v136»))
                                            [(Pcon NONE [Pvar «v135»; Pvar «v134»],
                                              Mat (Var (Short «v134»))
                                                [(Pcon NONE [Pvar «v133»; Pvar «v132»],
                                                  Mat (Var (Short «v132»))
                                                    [(Pcon NONE [Pvar «v131»; Pvar «v130»],
                                                      Mat (Var (Short «v130»))
                                                        [(Pcon NONE [Pvar «v129»; Pvar «v128»],Var (Short «v131»))])])])])];
                                    Var (Short «v142»)]])
                             (Let (SOME «v117»)
                                (App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «exists»));
                                       Fun «v126»
                                         (Mat (Var (Short «v126»))
                                            [(Pcon NONE [Pvar «v125»; Pvar «v124»],
                                              Mat (Var (Short «v124»))
                                                [(Pcon NONE [Pvar «v123»; Pvar «v122»],
                                                  Mat (Var (Short «v122»))
                                                    [(Pcon NONE [Pvar «v121»; Pvar «v120»],
                                                      Mat (Var (Short «v120»))
                                                        [(Pcon NONE [Pvar «v119»; Pvar «v118»],Var (Short «v119»))])])])])];
                                    Var (Short «v142»)])
                                (Let (SOME «v107»)
                                   (App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «map»));
                                          Fun «v116»
                                            (Mat (Var (Short «v116»))
                                               [(Pcon NONE [Pvar «v115»; Pvar «v114»],
                                                 Mat (Var (Short «v114»))
                                                   [(Pcon NONE [Pvar «v113»; Pvar «v112»],
                                                     Mat (Var (Short «v112»))
                                                       [(Pcon NONE [Pvar «v111»; Pvar «v110»],
                                                         Mat (Var (Short «v110»))
                                                           [(Pcon NONE [Pvar «v109»; Pvar «v108»],
                                                             Con NONE
                                                               [Var (Short «v115»);
                                                                Con NONE [Var (Short «v113»); Var (Short «v108»)]])])])])])];
                                       Var (Short «v142»)])
                                   (Con NONE
                                      [App Opapp [App Opapp [Var (Short «max»); Var (Short «v140»)]; Var (Short «v127»)];
                                       Con NONE
                                         [Log Orelse (Var (Short «v117»)) (Var (Short «v138»));
                                          Con (SOME (Long «explorerProg» (Short «Letrec»)))
                                            [Var (Short «v150»); Var (Short «v107»); Var (Short «v137»)]]]))))])])));
            (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v157»; Pvar «v156»],
             Let (SOME «v155»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v156»)])
               (Mat (Var (Short «v155»))
                  [(Pcon NONE [Pvar «v154»; Pvar «v153»],
                    Mat (Var (Short «v153»))
                      [(Pcon NONE [Pvar «v152»; Pvar «v151»],
                        Con NONE
                          [Var (Short «v154»);
                           Con NONE
                             [Var (Short «v152»);
                              Con (SOME (Long «explorerProg» (Short «Tick»))) [Var (Short «v157»); Var (Short «v151»)]]])])]))]));
     («flat_pattern_compile_exps»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Lit (IntLit 0);
                Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Let (SOME «v10»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v13»)]; Var (Short «v12»)])
               (Mat (Var (Short «v10»))
                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        Let (SOME «v5»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v13»)]; Var (Short «v11»)])
                          (Mat (Var (Short «v5»))
                             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                               Mat (Var (Short «v3»))
                                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                   Con NONE
                                     [App Opapp [App Opapp [Var (Short «max»); Var (Short «v9»)]; Var (Short «v4»)];
                                      Con NONE
                                        [Log Orelse (Var (Short «v7»)) (Var (Short «v2»));
                                         Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v1»)]]])])]))])]))]));
     («flat_pattern_compile_match»,«v16»,
      Fun «v17»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Lit (IntLit 0);
                Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v15»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Let (SOME «v11»)
                   (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v16»)]; Var (Short «v12»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Let (SOME «v6»)
                              (App Opapp
                                 [Var (Short «flat_pattern_max_dec_name»);
                                  App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v13»)]])
                              (Let (SOME «v5»)
                                 (App Opapp
                                    [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v16»)];
                                     Var (Short «v14»)])
                                 (Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [App Opapp
                                               [App Opapp [Var (Short «max»); Var (Short «v10»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «max»); Var (Short «v6»)]; Var (Short «v4»)]];
                                             Con NONE
                                               [Log Orelse (Var (Short «v8»)) (Var (Short «v2»));
                                                Con (SOME (Short «::»))
                                                  [Con NONE [Var (Short «v13»); Var (Short «v7»)]; Var (Short «v1»)]]])])])))])]))])]))]
    «flat_pattern_compile_exp» -/
def flat_pattern_compile_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_193 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_compile_exp"), implode (lit "v158"),
        Fun (implode (lit "v159"))
          (Mat (Ident («namespace».Short (implode (lit "v159"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]])])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                Let (some (implode (lit "v22")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v24")))])
                  (Mat (Ident («namespace».Short (implode (lit "v22"))))
                    [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                        Mat (Ident («namespace».Short (implode (lit "v20"))))
                          [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              Let (some (implode (lit "v17")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v23")))])
                                (Mat (Ident («namespace».Short (implode (lit "v17"))))
                                  [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                                        [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                            Let (some (implode (lit "v12")))
                                              (App (Arith ast.Add IntT)
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v21")))],
                                                      Ident («namespace».Short (implode (lit "v16")))],
                                                  ast.Lit (IntLit (int_of_num 2))])
                                              (Let (some (implode (lit "v11")))
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "flat_pattern_enc_num_to_name"))),
                                                    Ident («namespace».Short (implode (lit "v12")))])
                                                (Let (some (implode (lit "v10")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_local")))))
                                                    [Ident («namespace».Short (implode (lit "v25"))),
                                                      Ident («namespace».Short (implode (lit "v11")))])
                                                  (Let (some (implode (lit "v9")))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v25"))),
                                                        Ident («namespace».Short (implode (lit "v10")))])
                                                    (Let (some (implode (lit "v8")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "flat_pattern_compile_pats"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v158")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v14")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v25")))],
                                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                                  Ident («namespace».Short (implode (lit "v10")))],
                                                              Ident («namespace».Short (implode (lit "v9")))],
                                                          Ident («namespace».Short (implode (lit "v13")))])
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v19"))))
                                                                (Ident («namespace».Short (implode (lit "v14")))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Handle")))))
                                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                                  Ident («namespace».Short (implode (lit "v18"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Pvar")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]))))))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                          [Ident («namespace».Short (implode (lit "v27"))),
                            Ident («namespace».Short (implode (lit "v26")))]]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                Let (some (implode (lit "v32")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v33")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v32"))))
                    [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                        Mat (Ident («namespace».Short (implode (lit "v30"))))
                          [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v31"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v29"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Ident («namespace».Short (implode (lit "v35"))),
                                          Ident («namespace».Short (implode (lit "v34"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "rev")))),
                                              Ident («namespace».Short (implode (lit "v28")))]]]])])])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Con none
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "flat_pattern_dec_name_to_num"))),
                        Ident («namespace».Short (implode (lit "v36")))],
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Ident («namespace».Short (implode (lit "v37"))),
                            Ident («namespace».Short (implode (lit "v36")))]]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Let (some (implode (lit "v42")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v43")))])
                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        Mat (Ident («namespace».Short (implode (lit "v40"))))
                          [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v41"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v39"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v44"))),
                                          Ident («namespace».Short (implode (lit "v38")))]]])])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v53")), Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                Let (some (implode (lit "v50")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v51")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v50"))))
                    [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                        Mat (Ident («namespace».Short (implode (lit "v48"))))
                          [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v49"))),
                                  Con none
                                    [Log Orelse (Ident («namespace».Short (implode (lit "v47"))))
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_pattern_op_sets_globals"))),
                                            Ident («namespace».Short (implode (lit "v52")))]),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Ident («namespace».Short (implode (lit "v53"))),
                                          Ident («namespace».Short (implode (lit "v52"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "rev")))),
                                              Ident («namespace».Short (implode (lit "v46")))]]]])])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70")),
                    Pvar (implode (lit "v69"))],
                Let (some (implode (lit "v68")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v71")))])
                  (Mat (Ident («namespace».Short (implode (lit "v68"))))
                    [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                        Mat (Ident («namespace».Short (implode (lit "v66"))))
                          [(Pcon none [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                              Let (some (implode (lit "v63")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v70")))])
                                (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                  [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                      Mat (Ident («namespace».Short (implode (lit "v61"))))
                                        [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                            Let (some (implode (lit "v58")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                                      Ident («namespace».Short (implode (lit "v158")))],
                                                  Ident («namespace».Short (implode (lit "v69")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v58"))))
                                                [(Pcon none [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v56"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                                          Con none
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "max"))),
                                                                      Ident («namespace».Short (implode (lit "v67")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v62")))],
                                                                      Ident («namespace».Short (implode (lit "v57")))]],
                                                              Con none
                                                                [Log Orelse
                                                                    (Ident («namespace».Short (implode (lit "v65"))))
                                                                    (Log Orelse
                                                                      (Ident («namespace».Short (implode (lit "v60"))))
                                                                      (Ident
                                                                        («namespace».Short (implode (lit "v55"))))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "flatlang_smartif"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v72")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v64")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v59")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v54")))]]])])]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v90")), Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                Let (some (implode (lit "v87")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v89")))])
                  (Mat (Ident («namespace».Short (implode (lit "v87"))))
                    [(Pcon none [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                        Mat (Ident («namespace».Short (implode (lit "v85"))))
                          [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                              Let (some (implode (lit "v82")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v88")))])
                                (Mat (Ident («namespace».Short (implode (lit "v82"))))
                                  [(Pcon none [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                                      Mat (Ident («namespace».Short (implode (lit "v80"))))
                                        [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                            Let (some (implode (lit "v77")))
                                              (App (Arith ast.Add IntT)
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v86")))],
                                                      Ident («namespace».Short (implode (lit "v81")))],
                                                  ast.Lit (IntLit (int_of_num 2))])
                                              (Let (some (implode (lit "v76")))
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "flat_pattern_enc_num_to_name"))),
                                                    Ident («namespace».Short (implode (lit "v77")))])
                                                (Let (some (implode (lit "v75")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_local")))))
                                                    [Ident («namespace».Short (implode (lit "v90"))),
                                                      Ident («namespace».Short (implode (lit "v76")))])
                                                  (Let (some (implode (lit "v74")))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v90"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Con")))))
                                                          [Ident («namespace».Short (implode (lit "v90"))),
                                                            Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Con none
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "backend_common_bind_tag"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Let (some (implode (lit "v73")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "flat_pattern_compile_pats"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v158")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v79")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v90")))],
                                                                      Ident («namespace».Short (implode (lit "v77")))],
                                                                  Ident («namespace».Short (implode (lit "v75")))],
                                                              Ident («namespace».Short (implode (lit "v74")))],
                                                          Ident («namespace».Short (implode (lit "v78")))])
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v77"))),
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v84"))))
                                                                (Ident («namespace».Short (implode (lit "v79")))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Let")))))
                                                                [Ident («namespace».Short (implode (lit "v90"))),
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Ident («namespace».Short (implode (lit "v76")))],
                                                                  Ident («namespace».Short (implode (lit "v83"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v73")))]]]))))))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v106")), Pvar (implode (lit "v105")), Pvar (implode (lit "v104")),
                    Pvar (implode (lit "v103"))],
                Let (some (implode (lit "v102")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v104")))])
                  (Mat (Ident («namespace».Short (implode (lit "v102"))))
                    [(Pcon none [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                        Mat (Ident («namespace».Short (implode (lit "v100"))))
                          [(Pcon none [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                              Let (some (implode (lit "v97")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v103")))])
                                (Mat (Ident («namespace».Short (implode (lit "v97"))))
                                  [(Pcon none [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                                      Mat (Ident («namespace».Short (implode (lit "v95"))))
                                        [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                                            Let (some (implode (lit "v91")))
                                              (Mat (Ident («namespace».Short (implode (lit "v105"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    ast.Lit (IntLit (int_of_num 0))),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v92"))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_pattern_dec_name_to_num"))),
                                                        Ident («namespace».Short (implode (lit "v92")))])])
                                              (Con none
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v101")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v96")))],
                                                          Ident («namespace».Short (implode (lit "v91")))]],
                                                  Con none
                                                    [Log Orelse (Ident («namespace».Short (implode (lit "v99"))))
                                                        (Ident («namespace».Short (implode (lit "v94")))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Let")))))
                                                        [Ident («namespace».Short (implode (lit "v106"))),
                                                          Ident («namespace».Short (implode (lit "v105"))),
                                                          Ident («namespace».Short (implode (lit "v98"))),
                                                          Ident
                                                            («namespace».Short (implode (lit "v93")))]]]))])]))])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v150")), Pvar (implode (lit "v149")), Pvar (implode (lit "v148"))],
                Let (some (implode (lit "v142")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v147"))
                            (Mat (Ident («namespace».Short (implode (lit "v147"))))
                              [(Pcon none [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                                  Mat (Ident («namespace».Short (implode (lit "v145"))))
                                    [(Pcon none [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v146"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v144"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_pattern_compile_exp"))),
                                                        Ident («namespace».Short (implode (lit "v158")))],
                                                    Ident («namespace».Short (implode (lit "v143")))]]])])])],
                      Ident («namespace».Short (implode (lit "v149")))])
                  (Let (some (implode (lit "v141")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                            Ident («namespace».Short (implode (lit "v158")))],
                        Ident («namespace».Short (implode (lit "v148")))])
                    (Mat (Ident («namespace».Short (implode (lit "v141"))))
                      [(Pcon none [Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                          Mat (Ident («namespace».Short (implode (lit "v139"))))
                            [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                                Let (some (implode (lit "v127")))
                                  (App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "rich_list_max_list")))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v136"))
                                                (Mat (Ident («namespace».Short (implode (lit "v136"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v135")), Pvar (implode (lit "v134"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v134"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v133")),
                                                                Pvar (implode (lit "v132"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v132"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v131")),
                                                                      Pvar (implode (lit "v130"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v130"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v129")),
                                                                            Pvar (implode (lit "v128"))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v131"))))])])])])],
                                          Ident («namespace».Short (implode (lit "v142")))]])
                                  (Let (some (implode (lit "v117")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "exists")))),
                                            Fun (implode (lit "v126"))
                                              (Mat (Ident («namespace».Short (implode (lit "v126"))))
                                                [(Pcon none [Pvar (implode (lit "v125")), Pvar (implode (lit "v124"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v124"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v123")), Pvar (implode (lit "v122"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v122"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v121")),
                                                                    Pvar (implode (lit "v120"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v120"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v119")),
                                                                          Pvar (implode (lit "v118"))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v119"))))])])])])],
                                        Ident («namespace».Short (implode (lit "v142")))])
                                    (Let (some (implode (lit "v107")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v116"))
                                                (Mat (Ident («namespace».Short (implode (lit "v116"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v115")), Pvar (implode (lit "v114"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v113")),
                                                                Pvar (implode (lit "v112"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v112"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v111")),
                                                                      Pvar (implode (lit "v110"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v110"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v109")),
                                                                            Pvar (implode (lit "v108"))],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v115"))),
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v113"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v108")))]])])])])])],
                                          Ident («namespace».Short (implode (lit "v142")))])
                                      (Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "max"))),
                                                  Ident («namespace».Short (implode (lit "v140")))],
                                              Ident («namespace».Short (implode (lit "v127")))],
                                          Con none
                                            [Log Orelse (Ident («namespace».Short (implode (lit "v117"))))
                                                (Ident («namespace».Short (implode (lit "v138")))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Letrec")))))
                                                [Ident («namespace».Short (implode (lit "v150"))),
                                                  Ident («namespace».Short (implode (lit "v107"))),
                                                  Ident («namespace».Short (implode (lit "v137")))]]]))))])]))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                  [Pvar (implode (lit "v157")), Pvar (implode (lit "v156"))],
                Let (some (implode (lit "v155")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v156")))])
                  (Mat (Ident («namespace».Short (implode (lit "v155"))))
                    [(Pcon none [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                        Mat (Ident («namespace».Short (implode (lit "v153"))))
                          [(Pcon none [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v154"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v152"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Tick")))))
                                        [Ident («namespace».Short (implode (lit "v157"))),
                                          Ident («namespace».Short (implode (lit "v151")))]]])])]))])),
      (implode (lit "flat_pattern_compile_exps"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Let (some (implode (lit "v10")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))])
                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              Let (some (implode (lit "v5")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                            Con none
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "max"))),
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Con none
                                                  [Log Orelse (Ident («namespace».Short (implode (lit "v7"))))
                                                      (Ident («namespace».Short (implode (lit "v2")))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]]])])]))])]))])),
      (implode (lit "flat_pattern_compile_match"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_pattern_max_dec_name"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                                              Ident («namespace».Short (implode (lit "v13")))]])
                                      (Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "max"))),
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Ident («namespace».Short (implode (lit "v4")))]],
                                                        Con none
                                                          [Log Orelse (Ident («namespace».Short (implode (lit "v8"))))
                                                              (Ident («namespace».Short (implode (lit "v2")))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Ident («namespace».Short (implode (lit "v13"))),
                                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v1")))]]])])])))])]))])]))]
    (implode (lit "flat_pattern_compile_exp"))

/- HOL4: flat_pattern_compile_exps_v =
  Recclosure (merge_env from_cakeProg_env_193 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_compile_exp»,«v158»,
      Fun «v159»
        (Mat (Var (Short «v159»))
           [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v7»; Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v6»)])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Var (Short «v4»);
                           Con NONE
                             [Var (Short «v2»);
                              Con (SOME (Long «explorerProg» (Short «Raise»))) [Var (Short «v7»); Var (Short «v1»)]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
             Let (SOME «v22»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v24»)])
               (Mat (Var (Short «v22»))
                  [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                    Mat (Var (Short «v20»))
                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                        Let (SOME «v17»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v158»)];
                              Var (Short «v23»)])
                          (Mat (Var (Short «v17»))
                             [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                               Mat (Var (Short «v15»))
                                 [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                   Let (SOME «v12»)
                                     (App (Arith Add IntT)
                                        [App Opapp [App Opapp [Var (Short «max»); Var (Short «v21»)]; Var (Short «v16»)];
                                         Lit (IntLit 2)])
                                     (Let (SOME «v11»)
                                        (App Opapp [Var (Short «flat_pattern_enc_num_to_name»); Var (Short «v12»)])
                                        (Let (SOME «v10»)
                                           (Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                              [Var (Short «v25»); Var (Short «v11»)])
                                           (Let (SOME «v9»)
                                              (Con (SOME (Long «explorerProg» (Short «Raise»)))
                                                 [Var (Short «v25»); Var (Short «v10»)])
                                              (Let (SOME «v8»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «flat_pattern_compile_pats»);
                                                                       Var (Short «v158»)]; Var (Short «v14»)];
                                                                 Var (Short «v25»)]; Var (Short «v12»)];
                                                           Var (Short «v10»)]; Var (Short «v9»)]; Var (Short «v13»)])
                                                 (Con NONE
                                                    [Var (Short «v12»);
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v19»)) (Var (Short «v14»));
                                                        Con (SOME (Long «explorerProg» (Short «Handle»)))
                                                          [Var (Short «v25»); Var (Short «v18»);
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Con (SOME (Long «explorerProg» (Short «Pvar»)))
                                                                   [Var (Short «v11»)]; Var (Short «v8»)];
                                                              Con (SOME (Short «[]»)) []]]]]))))))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v27»; Pvar «v26»],
             Con NONE
               [Lit (IntLit 0);
                Con NONE
                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                   Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v27»); Var (Short «v26»)]]]);
            (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
             Let (SOME «v32»)
               (App Opapp
                  [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v158»)];
                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v33»)]])
               (Mat (Var (Short «v32»))
                  [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                    Mat (Var (Short «v30»))
                      [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                        Con NONE
                          [Var (Short «v31»);
                           Con NONE
                             [Var (Short «v29»);
                              Con (SOME (Long «explorerProg» (Short «Con»)))
                                [Var (Short «v35»); Var (Short «v34»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v28»)]]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v37»; Pvar «v36»],
             Con NONE
               [App Opapp [Var (Short «flat_pattern_dec_name_to_num»); Var (Short «v36»)];
                Con NONE
                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                   Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v37»); Var (Short «v36»)]]]);
            (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v45»; Pvar «v44»; Pvar «v43»],
             Let (SOME «v42»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v43»)])
               (Mat (Var (Short «v42»))
                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                    Mat (Var (Short «v40»))
                      [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                        Con NONE
                          [Var (Short «v41»);
                           Con NONE
                             [Var (Short «v39»);
                              Con (SOME (Long «explorerProg» (Short «Fun»)))
                                [Var (Short «v45»); Var (Short «v44»); Var (Short «v38»)]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v53»; Pvar «v52»; Pvar «v51»],
             Let (SOME «v50»)
               (App Opapp
                  [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v158»)];
                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v51»)]])
               (Mat (Var (Short «v50»))
                  [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                    Mat (Var (Short «v48»))
                      [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                        Con NONE
                          [Var (Short «v49»);
                           Con NONE
                             [Log Orelse (Var (Short «v47»))
                                (App Opapp [Var (Short «flat_pattern_op_sets_globals»); Var (Short «v52»)]);
                              Con (SOME (Long «explorerProg» (Short «App»)))
                                [Var (Short «v53»); Var (Short «v52»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v46»)]]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»],
             Let (SOME «v68»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v71»)])
               (Mat (Var (Short «v68»))
                  [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                    Mat (Var (Short «v66»))
                      [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                        Let (SOME «v63»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v70»)])
                          (Mat (Var (Short «v63»))
                             [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                               Mat (Var (Short «v61»))
                                 [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                                   Let (SOME «v58»)
                                     (App Opapp
                                        [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                                         Var (Short «v69»)])
                                     (Mat (Var (Short «v58»))
                                        [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                                          Mat (Var (Short «v56»))
                                            [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                                              Con NONE
                                                [App Opapp
                                                   [App Opapp [Var (Short «max»); Var (Short «v67»)];
                                                    App Opapp
                                                      [App Opapp [Var (Short «max»); Var (Short «v62»)];
                                                       Var (Short «v57»)]];
                                                 Con NONE
                                                   [Log Orelse (Var (Short «v65»))
                                                      (Log Orelse (Var (Short «v60»)) (Var (Short «v55»)));
                                                    App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «flatlang_smartif»); Var (Short «v72»)];
                                                             Var (Short «v64»)]; Var (Short «v59»)]; Var (Short «v54»)]]])])]))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v90»; Pvar «v89»; Pvar «v88»],
             Let (SOME «v87»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v89»)])
               (Mat (Var (Short «v87»))
                  [(Pcon NONE [Pvar «v86»; Pvar «v85»],
                    Mat (Var (Short «v85»))
                      [(Pcon NONE [Pvar «v84»; Pvar «v83»],
                        Let (SOME «v82»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v158»)];
                              Var (Short «v88»)])
                          (Mat (Var (Short «v82»))
                             [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                               Mat (Var (Short «v80»))
                                 [(Pcon NONE [Pvar «v79»; Pvar «v78»],
                                   Let (SOME «v77»)
                                     (App (Arith Add IntT)
                                        [App Opapp [App Opapp [Var (Short «max»); Var (Short «v86»)]; Var (Short «v81»)];
                                         Lit (IntLit 2)])
                                     (Let (SOME «v76»)
                                        (App Opapp [Var (Short «flat_pattern_enc_num_to_name»); Var (Short «v77»)])
                                        (Let (SOME «v75»)
                                           (Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                              [Var (Short «v90»); Var (Short «v76»)])
                                           (Let (SOME «v74»)
                                              (Con (SOME (Long «explorerProg» (Short «Raise»)))
                                                 [Var (Short «v90»);
                                                  Con (SOME (Long «explorerProg» (Short «Con»)))
                                                    [Var (Short «v90»);
                                                     Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Var (Short «backend_common_bind_tag»);
                                                           Con (SOME (Short «None»)) []]]; Con (SOME (Short «[]»)) []]])
                                              (Let (SOME «v73»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «flat_pattern_compile_pats»);
                                                                       Var (Short «v158»)]; Var (Short «v79»)];
                                                                 Var (Short «v90»)]; Var (Short «v77»)];
                                                           Var (Short «v75»)]; Var (Short «v74»)]; Var (Short «v78»)])
                                                 (Con NONE
                                                    [Var (Short «v77»);
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v84»)) (Var (Short «v79»));
                                                        Con (SOME (Long «explorerProg» (Short «Let»)))
                                                          [Var (Short «v90»);
                                                           Con (SOME (Short «Some»)) [Var (Short «v76»)];
                                                           Var (Short «v83»); Var (Short «v73»)]]]))))))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v106»; Pvar «v105»; Pvar «v104»; Pvar «v103»],
             Let (SOME «v102»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v104»)])
               (Mat (Var (Short «v102»))
                  [(Pcon NONE [Pvar «v101»; Pvar «v100»],
                    Mat (Var (Short «v100»))
                      [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                        Let (SOME «v97»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                              Var (Short «v103»)])
                          (Mat (Var (Short «v97»))
                             [(Pcon NONE [Pvar «v96»; Pvar «v95»],
                               Mat (Var (Short «v95»))
                                 [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                                   Let (SOME «v91»)
                                     (Mat (Var (Short «v105»))
                                        [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                                         (Pcon (SOME (Short «Some»)) [Pvar «v92»],
                                          App Opapp [Var (Short «flat_pattern_dec_name_to_num»); Var (Short «v92»)])])
                                     (Con NONE
                                        [App Opapp
                                           [App Opapp [Var (Short «max»); Var (Short «v101»)];
                                            App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v96»)]; Var (Short «v91»)]];
                                         Con NONE
                                           [Log Orelse (Var (Short «v99»)) (Var (Short «v94»));
                                            Con (SOME (Long «explorerProg» (Short «Let»)))
                                              [Var (Short «v106»); Var (Short «v105»); Var (Short «v98»);
                                               Var (Short «v93»)]]]))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v150»; Pvar «v149»; Pvar «v148»],
             Let (SOME «v142»)
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v147»
                        (Mat (Var (Short «v147»))
                           [(Pcon NONE [Pvar «v146»; Pvar «v145»],
                             Mat (Var (Short «v145»))
                               [(Pcon NONE [Pvar «v144»; Pvar «v143»],
                                 Con NONE
                                   [Var (Short «v146»);
                                    Con NONE
                                      [Var (Short «v144»);
                                       App Opapp
                                         [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                                          Var (Short «v143»)]]])])])]; Var (Short «v149»)])
               (Let (SOME «v141»)
                  (App Opapp
                     [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v148»)])
                  (Mat (Var (Short «v141»))
                     [(Pcon NONE [Pvar «v140»; Pvar «v139»],
                       Mat (Var (Short «v139»))
                         [(Pcon NONE [Pvar «v138»; Pvar «v137»],
                           Let (SOME «v127»)
                             (App Opapp
                                [Var (Long «from_wordProg» (Short «rich_list_max_list»));
                                 App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «map»));
                                       Fun «v136»
                                         (Mat (Var (Short «v136»))
                                            [(Pcon NONE [Pvar «v135»; Pvar «v134»],
                                              Mat (Var (Short «v134»))
                                                [(Pcon NONE [Pvar «v133»; Pvar «v132»],
                                                  Mat (Var (Short «v132»))
                                                    [(Pcon NONE [Pvar «v131»; Pvar «v130»],
                                                      Mat (Var (Short «v130»))
                                                        [(Pcon NONE [Pvar «v129»; Pvar «v128»],Var (Short «v131»))])])])])];
                                    Var (Short «v142»)]])
                             (Let (SOME «v117»)
                                (App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «exists»));
                                       Fun «v126»
                                         (Mat (Var (Short «v126»))
                                            [(Pcon NONE [Pvar «v125»; Pvar «v124»],
                                              Mat (Var (Short «v124»))
                                                [(Pcon NONE [Pvar «v123»; Pvar «v122»],
                                                  Mat (Var (Short «v122»))
                                                    [(Pcon NONE [Pvar «v121»; Pvar «v120»],
                                                      Mat (Var (Short «v120»))
                                                        [(Pcon NONE [Pvar «v119»; Pvar «v118»],Var (Short «v119»))])])])])];
                                    Var (Short «v142»)])
                                (Let (SOME «v107»)
                                   (App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «map»));
                                          Fun «v116»
                                            (Mat (Var (Short «v116»))
                                               [(Pcon NONE [Pvar «v115»; Pvar «v114»],
                                                 Mat (Var (Short «v114»))
                                                   [(Pcon NONE [Pvar «v113»; Pvar «v112»],
                                                     Mat (Var (Short «v112»))
                                                       [(Pcon NONE [Pvar «v111»; Pvar «v110»],
                                                         Mat (Var (Short «v110»))
                                                           [(Pcon NONE [Pvar «v109»; Pvar «v108»],
                                                             Con NONE
                                                               [Var (Short «v115»);
                                                                Con NONE [Var (Short «v113»); Var (Short «v108»)]])])])])])];
                                       Var (Short «v142»)])
                                   (Con NONE
                                      [App Opapp [App Opapp [Var (Short «max»); Var (Short «v140»)]; Var (Short «v127»)];
                                       Con NONE
                                         [Log Orelse (Var (Short «v117»)) (Var (Short «v138»));
                                          Con (SOME (Long «explorerProg» (Short «Letrec»)))
                                            [Var (Short «v150»); Var (Short «v107»); Var (Short «v137»)]]]))))])])));
            (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v157»; Pvar «v156»],
             Let (SOME «v155»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v156»)])
               (Mat (Var (Short «v155»))
                  [(Pcon NONE [Pvar «v154»; Pvar «v153»],
                    Mat (Var (Short «v153»))
                      [(Pcon NONE [Pvar «v152»; Pvar «v151»],
                        Con NONE
                          [Var (Short «v154»);
                           Con NONE
                             [Var (Short «v152»);
                              Con (SOME (Long «explorerProg» (Short «Tick»))) [Var (Short «v157»); Var (Short «v151»)]]])])]))]));
     («flat_pattern_compile_exps»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Lit (IntLit 0);
                Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Let (SOME «v10»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v13»)]; Var (Short «v12»)])
               (Mat (Var (Short «v10»))
                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        Let (SOME «v5»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v13»)]; Var (Short «v11»)])
                          (Mat (Var (Short «v5»))
                             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                               Mat (Var (Short «v3»))
                                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                   Con NONE
                                     [App Opapp [App Opapp [Var (Short «max»); Var (Short «v9»)]; Var (Short «v4»)];
                                      Con NONE
                                        [Log Orelse (Var (Short «v7»)) (Var (Short «v2»));
                                         Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v1»)]]])])]))])]))]));
     («flat_pattern_compile_match»,«v16»,
      Fun «v17»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Lit (IntLit 0);
                Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v15»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Let (SOME «v11»)
                   (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v16»)]; Var (Short «v12»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Let (SOME «v6»)
                              (App Opapp
                                 [Var (Short «flat_pattern_max_dec_name»);
                                  App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v13»)]])
                              (Let (SOME «v5»)
                                 (App Opapp
                                    [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v16»)];
                                     Var (Short «v14»)])
                                 (Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [App Opapp
                                               [App Opapp [Var (Short «max»); Var (Short «v10»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «max»); Var (Short «v6»)]; Var (Short «v4»)]];
                                             Con NONE
                                               [Log Orelse (Var (Short «v8»)) (Var (Short «v2»));
                                                Con (SOME (Short «::»))
                                                  [Con NONE [Var (Short «v13»); Var (Short «v7»)]; Var (Short «v1»)]]])])])))])]))])]))]
    «flat_pattern_compile_exps» -/
def flat_pattern_compile_exps_v : v :=
  Recclosure (merge_env from_cakeProg_env_193 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_compile_exp"), implode (lit "v158"),
        Fun (implode (lit "v159"))
          (Mat (Ident («namespace».Short (implode (lit "v159"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]])])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                Let (some (implode (lit "v22")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v24")))])
                  (Mat (Ident («namespace».Short (implode (lit "v22"))))
                    [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                        Mat (Ident («namespace».Short (implode (lit "v20"))))
                          [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              Let (some (implode (lit "v17")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v23")))])
                                (Mat (Ident («namespace».Short (implode (lit "v17"))))
                                  [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                                        [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                            Let (some (implode (lit "v12")))
                                              (App (Arith ast.Add IntT)
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v21")))],
                                                      Ident («namespace».Short (implode (lit "v16")))],
                                                  ast.Lit (IntLit (int_of_num 2))])
                                              (Let (some (implode (lit "v11")))
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "flat_pattern_enc_num_to_name"))),
                                                    Ident («namespace».Short (implode (lit "v12")))])
                                                (Let (some (implode (lit "v10")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_local")))))
                                                    [Ident («namespace».Short (implode (lit "v25"))),
                                                      Ident («namespace».Short (implode (lit "v11")))])
                                                  (Let (some (implode (lit "v9")))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v25"))),
                                                        Ident («namespace».Short (implode (lit "v10")))])
                                                    (Let (some (implode (lit "v8")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "flat_pattern_compile_pats"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v158")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v14")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v25")))],
                                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                                  Ident («namespace».Short (implode (lit "v10")))],
                                                              Ident («namespace».Short (implode (lit "v9")))],
                                                          Ident («namespace».Short (implode (lit "v13")))])
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v19"))))
                                                                (Ident («namespace».Short (implode (lit "v14")))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Handle")))))
                                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                                  Ident («namespace».Short (implode (lit "v18"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Pvar")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]))))))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                          [Ident («namespace».Short (implode (lit "v27"))),
                            Ident («namespace».Short (implode (lit "v26")))]]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                Let (some (implode (lit "v32")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v33")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v32"))))
                    [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                        Mat (Ident («namespace».Short (implode (lit "v30"))))
                          [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v31"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v29"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Ident («namespace».Short (implode (lit "v35"))),
                                          Ident («namespace».Short (implode (lit "v34"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "rev")))),
                                              Ident («namespace».Short (implode (lit "v28")))]]]])])])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Con none
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "flat_pattern_dec_name_to_num"))),
                        Ident («namespace».Short (implode (lit "v36")))],
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Ident («namespace».Short (implode (lit "v37"))),
                            Ident («namespace».Short (implode (lit "v36")))]]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Let (some (implode (lit "v42")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v43")))])
                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        Mat (Ident («namespace».Short (implode (lit "v40"))))
                          [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v41"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v39"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v44"))),
                                          Ident («namespace».Short (implode (lit "v38")))]]])])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v53")), Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                Let (some (implode (lit "v50")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v51")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v50"))))
                    [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                        Mat (Ident («namespace».Short (implode (lit "v48"))))
                          [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v49"))),
                                  Con none
                                    [Log Orelse (Ident («namespace».Short (implode (lit "v47"))))
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_pattern_op_sets_globals"))),
                                            Ident («namespace».Short (implode (lit "v52")))]),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Ident («namespace».Short (implode (lit "v53"))),
                                          Ident («namespace».Short (implode (lit "v52"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "rev")))),
                                              Ident («namespace».Short (implode (lit "v46")))]]]])])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70")),
                    Pvar (implode (lit "v69"))],
                Let (some (implode (lit "v68")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v71")))])
                  (Mat (Ident («namespace».Short (implode (lit "v68"))))
                    [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                        Mat (Ident («namespace».Short (implode (lit "v66"))))
                          [(Pcon none [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                              Let (some (implode (lit "v63")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v70")))])
                                (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                  [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                      Mat (Ident («namespace».Short (implode (lit "v61"))))
                                        [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                            Let (some (implode (lit "v58")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                                      Ident («namespace».Short (implode (lit "v158")))],
                                                  Ident («namespace».Short (implode (lit "v69")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v58"))))
                                                [(Pcon none [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v56"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                                          Con none
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "max"))),
                                                                      Ident («namespace».Short (implode (lit "v67")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v62")))],
                                                                      Ident («namespace».Short (implode (lit "v57")))]],
                                                              Con none
                                                                [Log Orelse
                                                                    (Ident («namespace».Short (implode (lit "v65"))))
                                                                    (Log Orelse
                                                                      (Ident («namespace».Short (implode (lit "v60"))))
                                                                      (Ident
                                                                        («namespace».Short (implode (lit "v55"))))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "flatlang_smartif"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v72")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v64")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v59")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v54")))]]])])]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v90")), Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                Let (some (implode (lit "v87")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v89")))])
                  (Mat (Ident («namespace».Short (implode (lit "v87"))))
                    [(Pcon none [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                        Mat (Ident («namespace».Short (implode (lit "v85"))))
                          [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                              Let (some (implode (lit "v82")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v88")))])
                                (Mat (Ident («namespace».Short (implode (lit "v82"))))
                                  [(Pcon none [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                                      Mat (Ident («namespace».Short (implode (lit "v80"))))
                                        [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                            Let (some (implode (lit "v77")))
                                              (App (Arith ast.Add IntT)
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v86")))],
                                                      Ident («namespace».Short (implode (lit "v81")))],
                                                  ast.Lit (IntLit (int_of_num 2))])
                                              (Let (some (implode (lit "v76")))
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "flat_pattern_enc_num_to_name"))),
                                                    Ident («namespace».Short (implode (lit "v77")))])
                                                (Let (some (implode (lit "v75")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_local")))))
                                                    [Ident («namespace».Short (implode (lit "v90"))),
                                                      Ident («namespace».Short (implode (lit "v76")))])
                                                  (Let (some (implode (lit "v74")))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v90"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Con")))))
                                                          [Ident («namespace».Short (implode (lit "v90"))),
                                                            Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Con none
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "backend_common_bind_tag"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Let (some (implode (lit "v73")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "flat_pattern_compile_pats"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v158")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v79")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v90")))],
                                                                      Ident («namespace».Short (implode (lit "v77")))],
                                                                  Ident («namespace».Short (implode (lit "v75")))],
                                                              Ident («namespace».Short (implode (lit "v74")))],
                                                          Ident («namespace».Short (implode (lit "v78")))])
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v77"))),
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v84"))))
                                                                (Ident («namespace».Short (implode (lit "v79")))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Let")))))
                                                                [Ident («namespace».Short (implode (lit "v90"))),
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Ident («namespace».Short (implode (lit "v76")))],
                                                                  Ident («namespace».Short (implode (lit "v83"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v73")))]]]))))))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v106")), Pvar (implode (lit "v105")), Pvar (implode (lit "v104")),
                    Pvar (implode (lit "v103"))],
                Let (some (implode (lit "v102")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v104")))])
                  (Mat (Ident («namespace».Short (implode (lit "v102"))))
                    [(Pcon none [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                        Mat (Ident («namespace».Short (implode (lit "v100"))))
                          [(Pcon none [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                              Let (some (implode (lit "v97")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v103")))])
                                (Mat (Ident («namespace».Short (implode (lit "v97"))))
                                  [(Pcon none [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                                      Mat (Ident («namespace».Short (implode (lit "v95"))))
                                        [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                                            Let (some (implode (lit "v91")))
                                              (Mat (Ident («namespace».Short (implode (lit "v105"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    ast.Lit (IntLit (int_of_num 0))),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v92"))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_pattern_dec_name_to_num"))),
                                                        Ident («namespace».Short (implode (lit "v92")))])])
                                              (Con none
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v101")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v96")))],
                                                          Ident («namespace».Short (implode (lit "v91")))]],
                                                  Con none
                                                    [Log Orelse (Ident («namespace».Short (implode (lit "v99"))))
                                                        (Ident («namespace».Short (implode (lit "v94")))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Let")))))
                                                        [Ident («namespace».Short (implode (lit "v106"))),
                                                          Ident («namespace».Short (implode (lit "v105"))),
                                                          Ident («namespace».Short (implode (lit "v98"))),
                                                          Ident
                                                            («namespace».Short (implode (lit "v93")))]]]))])]))])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v150")), Pvar (implode (lit "v149")), Pvar (implode (lit "v148"))],
                Let (some (implode (lit "v142")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v147"))
                            (Mat (Ident («namespace».Short (implode (lit "v147"))))
                              [(Pcon none [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                                  Mat (Ident («namespace».Short (implode (lit "v145"))))
                                    [(Pcon none [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v146"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v144"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_pattern_compile_exp"))),
                                                        Ident («namespace».Short (implode (lit "v158")))],
                                                    Ident («namespace».Short (implode (lit "v143")))]]])])])],
                      Ident («namespace».Short (implode (lit "v149")))])
                  (Let (some (implode (lit "v141")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                            Ident («namespace».Short (implode (lit "v158")))],
                        Ident («namespace».Short (implode (lit "v148")))])
                    (Mat (Ident («namespace».Short (implode (lit "v141"))))
                      [(Pcon none [Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                          Mat (Ident («namespace».Short (implode (lit "v139"))))
                            [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                                Let (some (implode (lit "v127")))
                                  (App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "rich_list_max_list")))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v136"))
                                                (Mat (Ident («namespace».Short (implode (lit "v136"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v135")), Pvar (implode (lit "v134"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v134"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v133")),
                                                                Pvar (implode (lit "v132"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v132"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v131")),
                                                                      Pvar (implode (lit "v130"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v130"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v129")),
                                                                            Pvar (implode (lit "v128"))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v131"))))])])])])],
                                          Ident («namespace».Short (implode (lit "v142")))]])
                                  (Let (some (implode (lit "v117")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "exists")))),
                                            Fun (implode (lit "v126"))
                                              (Mat (Ident («namespace».Short (implode (lit "v126"))))
                                                [(Pcon none [Pvar (implode (lit "v125")), Pvar (implode (lit "v124"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v124"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v123")), Pvar (implode (lit "v122"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v122"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v121")),
                                                                    Pvar (implode (lit "v120"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v120"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v119")),
                                                                          Pvar (implode (lit "v118"))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v119"))))])])])])],
                                        Ident («namespace».Short (implode (lit "v142")))])
                                    (Let (some (implode (lit "v107")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v116"))
                                                (Mat (Ident («namespace».Short (implode (lit "v116"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v115")), Pvar (implode (lit "v114"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v113")),
                                                                Pvar (implode (lit "v112"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v112"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v111")),
                                                                      Pvar (implode (lit "v110"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v110"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v109")),
                                                                            Pvar (implode (lit "v108"))],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v115"))),
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v113"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v108")))]])])])])])],
                                          Ident («namespace».Short (implode (lit "v142")))])
                                      (Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "max"))),
                                                  Ident («namespace».Short (implode (lit "v140")))],
                                              Ident («namespace».Short (implode (lit "v127")))],
                                          Con none
                                            [Log Orelse (Ident («namespace».Short (implode (lit "v117"))))
                                                (Ident («namespace».Short (implode (lit "v138")))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Letrec")))))
                                                [Ident («namespace».Short (implode (lit "v150"))),
                                                  Ident («namespace».Short (implode (lit "v107"))),
                                                  Ident («namespace».Short (implode (lit "v137")))]]]))))])]))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                  [Pvar (implode (lit "v157")), Pvar (implode (lit "v156"))],
                Let (some (implode (lit "v155")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v156")))])
                  (Mat (Ident («namespace».Short (implode (lit "v155"))))
                    [(Pcon none [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                        Mat (Ident («namespace».Short (implode (lit "v153"))))
                          [(Pcon none [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v154"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v152"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Tick")))))
                                        [Ident («namespace».Short (implode (lit "v157"))),
                                          Ident («namespace».Short (implode (lit "v151")))]]])])]))])),
      (implode (lit "flat_pattern_compile_exps"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Let (some (implode (lit "v10")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))])
                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              Let (some (implode (lit "v5")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                            Con none
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "max"))),
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Con none
                                                  [Log Orelse (Ident («namespace».Short (implode (lit "v7"))))
                                                      (Ident («namespace».Short (implode (lit "v2")))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]]])])]))])]))])),
      (implode (lit "flat_pattern_compile_match"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_pattern_max_dec_name"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                                              Ident («namespace».Short (implode (lit "v13")))]])
                                      (Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "max"))),
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Ident («namespace».Short (implode (lit "v4")))]],
                                                        Con none
                                                          [Log Orelse (Ident («namespace».Short (implode (lit "v8"))))
                                                              (Ident («namespace».Short (implode (lit "v2")))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Ident («namespace».Short (implode (lit "v13"))),
                                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v1")))]]])])])))])]))])]))]
    (implode (lit "flat_pattern_compile_exps"))

/- HOL4: flat_pattern_compile_match_v =
  Recclosure (merge_env from_cakeProg_env_193 (merge_env from_flatProg_env_54 init_env))
    [(«flat_pattern_compile_exp»,«v158»,
      Fun «v159»
        (Mat (Var (Short «v159»))
           [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v7»; Pvar «v6»],
             Let (SOME «v5»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v6»)])
               (Mat (Var (Short «v5»))
                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                    Mat (Var (Short «v3»))
                      [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                        Con NONE
                          [Var (Short «v4»);
                           Con NONE
                             [Var (Short «v2»);
                              Con (SOME (Long «explorerProg» (Short «Raise»))) [Var (Short «v7»); Var (Short «v1»)]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
             Let (SOME «v22»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v24»)])
               (Mat (Var (Short «v22»))
                  [(Pcon NONE [Pvar «v21»; Pvar «v20»],
                    Mat (Var (Short «v20»))
                      [(Pcon NONE [Pvar «v19»; Pvar «v18»],
                        Let (SOME «v17»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v158»)];
                              Var (Short «v23»)])
                          (Mat (Var (Short «v17»))
                             [(Pcon NONE [Pvar «v16»; Pvar «v15»],
                               Mat (Var (Short «v15»))
                                 [(Pcon NONE [Pvar «v14»; Pvar «v13»],
                                   Let (SOME «v12»)
                                     (App (Arith Add IntT)
                                        [App Opapp [App Opapp [Var (Short «max»); Var (Short «v21»)]; Var (Short «v16»)];
                                         Lit (IntLit 2)])
                                     (Let (SOME «v11»)
                                        (App Opapp [Var (Short «flat_pattern_enc_num_to_name»); Var (Short «v12»)])
                                        (Let (SOME «v10»)
                                           (Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                              [Var (Short «v25»); Var (Short «v11»)])
                                           (Let (SOME «v9»)
                                              (Con (SOME (Long «explorerProg» (Short «Raise»)))
                                                 [Var (Short «v25»); Var (Short «v10»)])
                                              (Let (SOME «v8»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «flat_pattern_compile_pats»);
                                                                       Var (Short «v158»)]; Var (Short «v14»)];
                                                                 Var (Short «v25»)]; Var (Short «v12»)];
                                                           Var (Short «v10»)]; Var (Short «v9»)]; Var (Short «v13»)])
                                                 (Con NONE
                                                    [Var (Short «v12»);
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v19»)) (Var (Short «v14»));
                                                        Con (SOME (Long «explorerProg» (Short «Handle»)))
                                                          [Var (Short «v25»); Var (Short «v18»);
                                                           Con (SOME (Short «::»))
                                                             [Con NONE
                                                                [Con (SOME (Long «explorerProg» (Short «Pvar»)))
                                                                   [Var (Short «v11»)]; Var (Short «v8»)];
                                                              Con (SOME (Short «[]»)) []]]]]))))))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v27»; Pvar «v26»],
             Con NONE
               [Lit (IntLit 0);
                Con NONE
                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                   Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v27»); Var (Short «v26»)]]]);
            (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v35»; Pvar «v34»; Pvar «v33»],
             Let (SOME «v32»)
               (App Opapp
                  [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v158»)];
                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v33»)]])
               (Mat (Var (Short «v32»))
                  [(Pcon NONE [Pvar «v31»; Pvar «v30»],
                    Mat (Var (Short «v30»))
                      [(Pcon NONE [Pvar «v29»; Pvar «v28»],
                        Con NONE
                          [Var (Short «v31»);
                           Con NONE
                             [Var (Short «v29»);
                              Con (SOME (Long «explorerProg» (Short «Con»)))
                                [Var (Short «v35»); Var (Short «v34»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v28»)]]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v37»; Pvar «v36»],
             Con NONE
               [App Opapp [Var (Short «flat_pattern_dec_name_to_num»); Var (Short «v36»)];
                Con NONE
                  [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)];
                   Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v37»); Var (Short «v36»)]]]);
            (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v45»; Pvar «v44»; Pvar «v43»],
             Let (SOME «v42»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v43»)])
               (Mat (Var (Short «v42»))
                  [(Pcon NONE [Pvar «v41»; Pvar «v40»],
                    Mat (Var (Short «v40»))
                      [(Pcon NONE [Pvar «v39»; Pvar «v38»],
                        Con NONE
                          [Var (Short «v41»);
                           Con NONE
                             [Var (Short «v39»);
                              Con (SOME (Long «explorerProg» (Short «Fun»)))
                                [Var (Short «v45»); Var (Short «v44»); Var (Short «v38»)]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v53»; Pvar «v52»; Pvar «v51»],
             Let (SOME «v50»)
               (App Opapp
                  [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v158»)];
                   App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v51»)]])
               (Mat (Var (Short «v50»))
                  [(Pcon NONE [Pvar «v49»; Pvar «v48»],
                    Mat (Var (Short «v48»))
                      [(Pcon NONE [Pvar «v47»; Pvar «v46»],
                        Con NONE
                          [Var (Short «v49»);
                           Con NONE
                             [Log Orelse (Var (Short «v47»))
                                (App Opapp [Var (Short «flat_pattern_op_sets_globals»); Var (Short «v52»)]);
                              Con (SOME (Long «explorerProg» (Short «App»)))
                                [Var (Short «v53»); Var (Short «v52»);
                                 App Opapp [Var (Long «List» (Short «rev»)); Var (Short «v46»)]]]])])]));
            (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v72»; Pvar «v71»; Pvar «v70»; Pvar «v69»],
             Let (SOME «v68»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v71»)])
               (Mat (Var (Short «v68»))
                  [(Pcon NONE [Pvar «v67»; Pvar «v66»],
                    Mat (Var (Short «v66»))
                      [(Pcon NONE [Pvar «v65»; Pvar «v64»],
                        Let (SOME «v63»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v70»)])
                          (Mat (Var (Short «v63»))
                             [(Pcon NONE [Pvar «v62»; Pvar «v61»],
                               Mat (Var (Short «v61»))
                                 [(Pcon NONE [Pvar «v60»; Pvar «v59»],
                                   Let (SOME «v58»)
                                     (App Opapp
                                        [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                                         Var (Short «v69»)])
                                     (Mat (Var (Short «v58»))
                                        [(Pcon NONE [Pvar «v57»; Pvar «v56»],
                                          Mat (Var (Short «v56»))
                                            [(Pcon NONE [Pvar «v55»; Pvar «v54»],
                                              Con NONE
                                                [App Opapp
                                                   [App Opapp [Var (Short «max»); Var (Short «v67»)];
                                                    App Opapp
                                                      [App Opapp [Var (Short «max»); Var (Short «v62»)];
                                                       Var (Short «v57»)]];
                                                 Con NONE
                                                   [Log Orelse (Var (Short «v65»))
                                                      (Log Orelse (Var (Short «v60»)) (Var (Short «v55»)));
                                                    App Opapp
                                                      [App Opapp
                                                         [App Opapp
                                                            [App Opapp
                                                               [Var (Short «flatlang_smartif»); Var (Short «v72»)];
                                                             Var (Short «v64»)]; Var (Short «v59»)]; Var (Short «v54»)]]])])]))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v90»; Pvar «v89»; Pvar «v88»],
             Let (SOME «v87»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v89»)])
               (Mat (Var (Short «v87»))
                  [(Pcon NONE [Pvar «v86»; Pvar «v85»],
                    Mat (Var (Short «v85»))
                      [(Pcon NONE [Pvar «v84»; Pvar «v83»],
                        Let (SOME «v82»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v158»)];
                              Var (Short «v88»)])
                          (Mat (Var (Short «v82»))
                             [(Pcon NONE [Pvar «v81»; Pvar «v80»],
                               Mat (Var (Short «v80»))
                                 [(Pcon NONE [Pvar «v79»; Pvar «v78»],
                                   Let (SOME «v77»)
                                     (App (Arith Add IntT)
                                        [App Opapp [App Opapp [Var (Short «max»); Var (Short «v86»)]; Var (Short «v81»)];
                                         Lit (IntLit 2)])
                                     (Let (SOME «v76»)
                                        (App Opapp [Var (Short «flat_pattern_enc_num_to_name»); Var (Short «v77»)])
                                        (Let (SOME «v75»)
                                           (Con (SOME (Long «explorerProg» (Short «Var_local»)))
                                              [Var (Short «v90»); Var (Short «v76»)])
                                           (Let (SOME «v74»)
                                              (Con (SOME (Long «explorerProg» (Short «Raise»)))
                                                 [Var (Short «v90»);
                                                  Con (SOME (Long «explorerProg» (Short «Con»)))
                                                    [Var (Short «v90»);
                                                     Con (SOME (Short «Some»))
                                                       [Con NONE
                                                          [Var (Short «backend_common_bind_tag»);
                                                           Con (SOME (Short «None»)) []]]; Con (SOME (Short «[]»)) []]])
                                              (Let (SOME «v73»)
                                                 (App Opapp
                                                    [App Opapp
                                                       [App Opapp
                                                          [App Opapp
                                                             [App Opapp
                                                                [App Opapp
                                                                   [App Opapp
                                                                      [Var (Short «flat_pattern_compile_pats»);
                                                                       Var (Short «v158»)]; Var (Short «v79»)];
                                                                 Var (Short «v90»)]; Var (Short «v77»)];
                                                           Var (Short «v75»)]; Var (Short «v74»)]; Var (Short «v78»)])
                                                 (Con NONE
                                                    [Var (Short «v77»);
                                                     Con NONE
                                                       [Log Orelse (Var (Short «v84»)) (Var (Short «v79»));
                                                        Con (SOME (Long «explorerProg» (Short «Let»)))
                                                          [Var (Short «v90»);
                                                           Con (SOME (Short «Some»)) [Var (Short «v76»)];
                                                           Var (Short «v83»); Var (Short «v73»)]]]))))))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v106»; Pvar «v105»; Pvar «v104»; Pvar «v103»],
             Let (SOME «v102»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v104»)])
               (Mat (Var (Short «v102»))
                  [(Pcon NONE [Pvar «v101»; Pvar «v100»],
                    Mat (Var (Short «v100»))
                      [(Pcon NONE [Pvar «v99»; Pvar «v98»],
                        Let (SOME «v97»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                              Var (Short «v103»)])
                          (Mat (Var (Short «v97»))
                             [(Pcon NONE [Pvar «v96»; Pvar «v95»],
                               Mat (Var (Short «v95»))
                                 [(Pcon NONE [Pvar «v94»; Pvar «v93»],
                                   Let (SOME «v91»)
                                     (Mat (Var (Short «v105»))
                                        [(Pcon (SOME (Short «None»)) [],Lit (IntLit 0));
                                         (Pcon (SOME (Short «Some»)) [Pvar «v92»],
                                          App Opapp [Var (Short «flat_pattern_dec_name_to_num»); Var (Short «v92»)])])
                                     (Con NONE
                                        [App Opapp
                                           [App Opapp [Var (Short «max»); Var (Short «v101»)];
                                            App Opapp
                                              [App Opapp [Var (Short «max»); Var (Short «v96»)]; Var (Short «v91»)]];
                                         Con NONE
                                           [Log Orelse (Var (Short «v99»)) (Var (Short «v94»));
                                            Con (SOME (Long «explorerProg» (Short «Let»)))
                                              [Var (Short «v106»); Var (Short «v105»); Var (Short «v98»);
                                               Var (Short «v93»)]]]))])]))])]));
            (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v150»; Pvar «v149»; Pvar «v148»],
             Let (SOME «v142»)
               (App Opapp
                  [App Opapp
                     [Var (Long «List» (Short «map»));
                      Fun «v147»
                        (Mat (Var (Short «v147»))
                           [(Pcon NONE [Pvar «v146»; Pvar «v145»],
                             Mat (Var (Short «v145»))
                               [(Pcon NONE [Pvar «v144»; Pvar «v143»],
                                 Con NONE
                                   [Var (Short «v146»);
                                    Con NONE
                                      [Var (Short «v144»);
                                       App Opapp
                                         [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)];
                                          Var (Short «v143»)]]])])])]; Var (Short «v149»)])
               (Let (SOME «v141»)
                  (App Opapp
                     [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v148»)])
                  (Mat (Var (Short «v141»))
                     [(Pcon NONE [Pvar «v140»; Pvar «v139»],
                       Mat (Var (Short «v139»))
                         [(Pcon NONE [Pvar «v138»; Pvar «v137»],
                           Let (SOME «v127»)
                             (App Opapp
                                [Var (Long «from_wordProg» (Short «rich_list_max_list»));
                                 App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «map»));
                                       Fun «v136»
                                         (Mat (Var (Short «v136»))
                                            [(Pcon NONE [Pvar «v135»; Pvar «v134»],
                                              Mat (Var (Short «v134»))
                                                [(Pcon NONE [Pvar «v133»; Pvar «v132»],
                                                  Mat (Var (Short «v132»))
                                                    [(Pcon NONE [Pvar «v131»; Pvar «v130»],
                                                      Mat (Var (Short «v130»))
                                                        [(Pcon NONE [Pvar «v129»; Pvar «v128»],Var (Short «v131»))])])])])];
                                    Var (Short «v142»)]])
                             (Let (SOME «v117»)
                                (App Opapp
                                   [App Opapp
                                      [Var (Long «List» (Short «exists»));
                                       Fun «v126»
                                         (Mat (Var (Short «v126»))
                                            [(Pcon NONE [Pvar «v125»; Pvar «v124»],
                                              Mat (Var (Short «v124»))
                                                [(Pcon NONE [Pvar «v123»; Pvar «v122»],
                                                  Mat (Var (Short «v122»))
                                                    [(Pcon NONE [Pvar «v121»; Pvar «v120»],
                                                      Mat (Var (Short «v120»))
                                                        [(Pcon NONE [Pvar «v119»; Pvar «v118»],Var (Short «v119»))])])])])];
                                    Var (Short «v142»)])
                                (Let (SOME «v107»)
                                   (App Opapp
                                      [App Opapp
                                         [Var (Long «List» (Short «map»));
                                          Fun «v116»
                                            (Mat (Var (Short «v116»))
                                               [(Pcon NONE [Pvar «v115»; Pvar «v114»],
                                                 Mat (Var (Short «v114»))
                                                   [(Pcon NONE [Pvar «v113»; Pvar «v112»],
                                                     Mat (Var (Short «v112»))
                                                       [(Pcon NONE [Pvar «v111»; Pvar «v110»],
                                                         Mat (Var (Short «v110»))
                                                           [(Pcon NONE [Pvar «v109»; Pvar «v108»],
                                                             Con NONE
                                                               [Var (Short «v115»);
                                                                Con NONE [Var (Short «v113»); Var (Short «v108»)]])])])])])];
                                       Var (Short «v142»)])
                                   (Con NONE
                                      [App Opapp [App Opapp [Var (Short «max»); Var (Short «v140»)]; Var (Short «v127»)];
                                       Con NONE
                                         [Log Orelse (Var (Short «v117»)) (Var (Short «v138»));
                                          Con (SOME (Long «explorerProg» (Short «Letrec»)))
                                            [Var (Short «v150»); Var (Short «v107»); Var (Short «v137»)]]]))))])])));
            (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v157»; Pvar «v156»],
             Let (SOME «v155»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v158»)]; Var (Short «v156»)])
               (Mat (Var (Short «v155»))
                  [(Pcon NONE [Pvar «v154»; Pvar «v153»],
                    Mat (Var (Short «v153»))
                      [(Pcon NONE [Pvar «v152»; Pvar «v151»],
                        Con NONE
                          [Var (Short «v154»);
                           Con NONE
                             [Var (Short «v152»);
                              Con (SOME (Long «explorerProg» (Short «Tick»))) [Var (Short «v157»); Var (Short «v151»)]]])])]))]));
     («flat_pattern_compile_exps»,«v13»,
      Fun «v14»
        (Mat (Var (Short «v14»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Lit (IntLit 0);
                Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v12»; Pvar «v11»],
             Let (SOME «v10»)
               (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v13»)]; Var (Short «v12»)])
               (Mat (Var (Short «v10»))
                  [(Pcon NONE [Pvar «v9»; Pvar «v8»],
                    Mat (Var (Short «v8»))
                      [(Pcon NONE [Pvar «v7»; Pvar «v6»],
                        Let (SOME «v5»)
                          (App Opapp
                             [App Opapp [Var (Short «flat_pattern_compile_exps»); Var (Short «v13»)]; Var (Short «v11»)])
                          (Mat (Var (Short «v5»))
                             [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                               Mat (Var (Short «v3»))
                                 [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                   Con NONE
                                     [App Opapp [App Opapp [Var (Short «max»); Var (Short «v9»)]; Var (Short «v4»)];
                                      Con NONE
                                        [Log Orelse (Var (Short «v7»)) (Var (Short «v2»));
                                         Con (SOME (Short «::»)) [Var (Short «v6»); Var (Short «v1»)]]])])]))])]))]));
     («flat_pattern_compile_match»,«v16»,
      Fun «v17»
        (Mat (Var (Short «v17»))
           [(Pcon (SOME (Short «[]»)) [],
             Con NONE
               [Lit (IntLit 0);
                Con NONE [App (Test (Compare Lt) IntT) [Lit (IntLit 0); Lit (IntLit 0)]; Con (SOME (Short «[]»)) []]]);
            (Pcon (SOME (Short «::»)) [Pvar «v15»; Pvar «v14»],
             Mat (Var (Short «v15»))
               [(Pcon NONE [Pvar «v13»; Pvar «v12»],
                 Let (SOME «v11»)
                   (App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v16»)]; Var (Short «v12»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Let (SOME «v6»)
                              (App Opapp
                                 [Var (Short «flat_pattern_max_dec_name»);
                                  App Opapp [Var (Short «flatlang_pat_bindings»); Var (Short «v13»)]])
                              (Let (SOME «v5»)
                                 (App Opapp
                                    [App Opapp [Var (Short «flat_pattern_compile_match»); Var (Short «v16»)];
                                     Var (Short «v14»)])
                                 (Mat (Var (Short «v5»))
                                    [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                      Mat (Var (Short «v3»))
                                        [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                                          Con NONE
                                            [App Opapp
                                               [App Opapp [Var (Short «max»); Var (Short «v10»)];
                                                App Opapp
                                                  [App Opapp [Var (Short «max»); Var (Short «v6»)]; Var (Short «v4»)]];
                                             Con NONE
                                               [Log Orelse (Var (Short «v8»)) (Var (Short «v2»));
                                                Con (SOME (Short «::»))
                                                  [Con NONE [Var (Short «v13»); Var (Short «v7»)]; Var (Short «v1»)]]])])])))])]))])]))]
    «flat_pattern_compile_match» -/
def flat_pattern_compile_match_v : v :=
  Recclosure (merge_env from_cakeProg_env_193 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_pattern_compile_exp"), implode (lit "v158"),
        Fun (implode (lit "v159"))
          (Mat (Ident («namespace».Short (implode (lit "v159"))))
            [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                  [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                Let (some (implode (lit "v5")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v6")))])
                  (Mat (Ident («namespace».Short (implode (lit "v5"))))
                    [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                        Mat (Ident («namespace».Short (implode (lit "v3"))))
                          [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v4"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v2"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Raise")))))
                                        [Ident («namespace».Short (implode (lit "v7"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]])])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                  [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
                Let (some (implode (lit "v22")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v24")))])
                  (Mat (Ident («namespace».Short (implode (lit "v22"))))
                    [(Pcon none [Pvar (implode (lit "v21")), Pvar (implode (lit "v20"))],
                        Mat (Ident («namespace».Short (implode (lit "v20"))))
                          [(Pcon none [Pvar (implode (lit "v19")), Pvar (implode (lit "v18"))],
                              Let (some (implode (lit "v17")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v23")))])
                                (Mat (Ident («namespace».Short (implode (lit "v17"))))
                                  [(Pcon none [Pvar (implode (lit "v16")), Pvar (implode (lit "v15"))],
                                      Mat (Ident («namespace».Short (implode (lit "v15"))))
                                        [(Pcon none [Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
                                            Let (some (implode (lit "v12")))
                                              (App (Arith ast.Add IntT)
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v21")))],
                                                      Ident («namespace».Short (implode (lit "v16")))],
                                                  ast.Lit (IntLit (int_of_num 2))])
                                              (Let (some (implode (lit "v11")))
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "flat_pattern_enc_num_to_name"))),
                                                    Ident («namespace».Short (implode (lit "v12")))])
                                                (Let (some (implode (lit "v10")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_local")))))
                                                    [Ident («namespace».Short (implode (lit "v25"))),
                                                      Ident («namespace».Short (implode (lit "v11")))])
                                                  (Let (some (implode (lit "v9")))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v25"))),
                                                        Ident («namespace».Short (implode (lit "v10")))])
                                                    (Let (some (implode (lit "v8")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "flat_pattern_compile_pats"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v158")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v14")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v25")))],
                                                                      Ident («namespace».Short (implode (lit "v12")))],
                                                                  Ident («namespace».Short (implode (lit "v10")))],
                                                              Ident («namespace».Short (implode (lit "v9")))],
                                                          Ident («namespace».Short (implode (lit "v13")))])
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v12"))),
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v19"))))
                                                                (Ident («namespace».Short (implode (lit "v14")))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Handle")))))
                                                                [Ident («namespace».Short (implode (lit "v25"))),
                                                                  Ident («namespace».Short (implode (lit "v18"))),
                                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                                    [Con none
                                                                        [Con
                                                                            (some
                                                                              («namespace».Long
                                                                                (implode (lit "explorerProg"))
                                                                                («namespace».Short
                                                                                  (implode (lit "Pvar")))))
                                                                            [Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v11")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v8")))],
                                                                      Con
                                                                        (some («namespace».Short (implode (lit "[]"))))
                                                                        []]]]]))))))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                  [Pvar (implode (lit "v27")), Pvar (implode (lit "v26"))],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                          [Ident («namespace».Short (implode (lit "v27"))),
                            Ident («namespace».Short (implode (lit "v26")))]]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                  [Pvar (implode (lit "v35")), Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
                Let (some (implode (lit "v32")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v33")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v32"))))
                    [(Pcon none [Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
                        Mat (Ident («namespace».Short (implode (lit "v30"))))
                          [(Pcon none [Pvar (implode (lit "v29")), Pvar (implode (lit "v28"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v31"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v29"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Con")))))
                                        [Ident («namespace».Short (implode (lit "v35"))),
                                          Ident («namespace».Short (implode (lit "v34"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "rev")))),
                                              Ident («namespace».Short (implode (lit "v28")))]]]])])])),
              (Pcon
                  (some
                    («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                  [Pvar (implode (lit "v37")), Pvar (implode (lit "v36"))],
                Con none
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "flat_pattern_dec_name_to_num"))),
                        Ident («namespace».Short (implode (lit "v36")))],
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con
                          (some
                            («namespace».Long (implode (lit "explorerProg"))
                              («namespace».Short (implode (lit "Var_local")))))
                          [Ident («namespace».Short (implode (lit "v37"))),
                            Ident («namespace».Short (implode (lit "v36")))]]]),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                  [Pvar (implode (lit "v45")), Pvar (implode (lit "v44")), Pvar (implode (lit "v43"))],
                Let (some (implode (lit "v42")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v43")))])
                  (Mat (Ident («namespace».Short (implode (lit "v42"))))
                    [(Pcon none [Pvar (implode (lit "v41")), Pvar (implode (lit "v40"))],
                        Mat (Ident («namespace».Short (implode (lit "v40"))))
                          [(Pcon none [Pvar (implode (lit "v39")), Pvar (implode (lit "v38"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v41"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v39"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Fun")))))
                                        [Ident («namespace».Short (implode (lit "v45"))),
                                          Ident («namespace».Short (implode (lit "v44"))),
                                          Ident («namespace».Short (implode (lit "v38")))]]])])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                  [Pvar (implode (lit "v53")), Pvar (implode (lit "v52")), Pvar (implode (lit "v51"))],
                Let (some (implode (lit "v50")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "rev")))),
                          Ident («namespace».Short (implode (lit "v51")))]])
                  (Mat (Ident («namespace».Short (implode (lit "v50"))))
                    [(Pcon none [Pvar (implode (lit "v49")), Pvar (implode (lit "v48"))],
                        Mat (Ident («namespace».Short (implode (lit "v48"))))
                          [(Pcon none [Pvar (implode (lit "v47")), Pvar (implode (lit "v46"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v49"))),
                                  Con none
                                    [Log Orelse (Ident («namespace».Short (implode (lit "v47"))))
                                        (App Opapp
                                          [Ident («namespace».Short (implode (lit "flat_pattern_op_sets_globals"))),
                                            Ident («namespace».Short (implode (lit "v52")))]),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "App")))))
                                        [Ident («namespace».Short (implode (lit "v53"))),
                                          Ident («namespace».Short (implode (lit "v52"))),
                                          App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "rev")))),
                                              Ident («namespace».Short (implode (lit "v46")))]]]])])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                  [Pvar (implode (lit "v72")), Pvar (implode (lit "v71")), Pvar (implode (lit "v70")),
                    Pvar (implode (lit "v69"))],
                Let (some (implode (lit "v68")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v71")))])
                  (Mat (Ident («namespace».Short (implode (lit "v68"))))
                    [(Pcon none [Pvar (implode (lit "v67")), Pvar (implode (lit "v66"))],
                        Mat (Ident («namespace».Short (implode (lit "v66"))))
                          [(Pcon none [Pvar (implode (lit "v65")), Pvar (implode (lit "v64"))],
                              Let (some (implode (lit "v63")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v70")))])
                                (Mat (Ident («namespace».Short (implode (lit "v63"))))
                                  [(Pcon none [Pvar (implode (lit "v62")), Pvar (implode (lit "v61"))],
                                      Mat (Ident («namespace».Short (implode (lit "v61"))))
                                        [(Pcon none [Pvar (implode (lit "v60")), Pvar (implode (lit "v59"))],
                                            Let (some (implode (lit "v58")))
                                              (App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                                      Ident («namespace».Short (implode (lit "v158")))],
                                                  Ident («namespace».Short (implode (lit "v69")))])
                                              (Mat (Ident («namespace».Short (implode (lit "v58"))))
                                                [(Pcon none [Pvar (implode (lit "v57")), Pvar (implode (lit "v56"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v56"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v55")), Pvar (implode (lit "v54"))],
                                                          Con none
                                                            [App Opapp
                                                                [App Opapp
                                                                    [Ident («namespace».Short (implode (lit "max"))),
                                                                      Ident («namespace».Short (implode (lit "v67")))],
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [Ident
                                                                            («namespace».Short (implode (lit "max"))),
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v62")))],
                                                                      Ident («namespace».Short (implode (lit "v57")))]],
                                                              Con none
                                                                [Log Orelse
                                                                    (Ident («namespace».Short (implode (lit "v65"))))
                                                                    (Log Orelse
                                                                      (Ident («namespace».Short (implode (lit "v60"))))
                                                                      (Ident
                                                                        («namespace».Short (implode (lit "v55"))))),
                                                                  App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit "flatlang_smartif"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v72")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v64")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v59")))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v54")))]]])])]))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                  [Pvar (implode (lit "v90")), Pvar (implode (lit "v89")), Pvar (implode (lit "v88"))],
                Let (some (implode (lit "v87")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v89")))])
                  (Mat (Ident («namespace».Short (implode (lit "v87"))))
                    [(Pcon none [Pvar (implode (lit "v86")), Pvar (implode (lit "v85"))],
                        Mat (Ident («namespace».Short (implode (lit "v85"))))
                          [(Pcon none [Pvar (implode (lit "v84")), Pvar (implode (lit "v83"))],
                              Let (some (implode (lit "v82")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v88")))])
                                (Mat (Ident («namespace».Short (implode (lit "v82"))))
                                  [(Pcon none [Pvar (implode (lit "v81")), Pvar (implode (lit "v80"))],
                                      Mat (Ident («namespace».Short (implode (lit "v80"))))
                                        [(Pcon none [Pvar (implode (lit "v79")), Pvar (implode (lit "v78"))],
                                            Let (some (implode (lit "v77")))
                                              (App (Arith ast.Add IntT)
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v86")))],
                                                      Ident («namespace».Short (implode (lit "v81")))],
                                                  ast.Lit (IntLit (int_of_num 2))])
                                              (Let (some (implode (lit "v76")))
                                                (App Opapp
                                                  [Ident
                                                      («namespace».Short
                                                        (implode (lit "flat_pattern_enc_num_to_name"))),
                                                    Ident («namespace».Short (implode (lit "v77")))])
                                                (Let (some (implode (lit "v75")))
                                                  (Con
                                                    (some
                                                      («namespace».Long (implode (lit "explorerProg"))
                                                        («namespace».Short (implode (lit "Var_local")))))
                                                    [Ident («namespace».Short (implode (lit "v90"))),
                                                      Ident («namespace».Short (implode (lit "v76")))])
                                                  (Let (some (implode (lit "v74")))
                                                    (Con
                                                      (some
                                                        («namespace».Long (implode (lit "explorerProg"))
                                                          («namespace».Short (implode (lit "Raise")))))
                                                      [Ident («namespace».Short (implode (lit "v90"))),
                                                        Con
                                                          (some
                                                            («namespace».Long (implode (lit "explorerProg"))
                                                              («namespace».Short (implode (lit "Con")))))
                                                          [Ident («namespace».Short (implode (lit "v90"))),
                                                            Con (some («namespace».Short (implode (lit "Some"))))
                                                              [Con none
                                                                  [Ident
                                                                      («namespace».Short
                                                                        (implode (lit "backend_common_bind_tag"))),
                                                                    Con
                                                                      (some («namespace».Short (implode (lit "None"))))
                                                                      []]],
                                                            Con (some («namespace».Short (implode (lit "[]")))) []]])
                                                    (Let (some (implode (lit "v73")))
                                                      (App Opapp
                                                        [App Opapp
                                                            [App Opapp
                                                                [App Opapp
                                                                    [App Opapp
                                                                        [App Opapp
                                                                            [App Opapp
                                                                                [Ident
                                                                                    («namespace».Short
                                                                                      (implode
                                                                                        (lit
                                                                                          "flat_pattern_compile_pats"))),
                                                                                  Ident
                                                                                    («namespace».Short
                                                                                      (implode (lit "v158")))],
                                                                              Ident
                                                                                («namespace».Short
                                                                                  (implode (lit "v79")))],
                                                                          Ident
                                                                            («namespace».Short (implode (lit "v90")))],
                                                                      Ident («namespace».Short (implode (lit "v77")))],
                                                                  Ident («namespace».Short (implode (lit "v75")))],
                                                              Ident («namespace».Short (implode (lit "v74")))],
                                                          Ident («namespace».Short (implode (lit "v78")))])
                                                      (Con none
                                                        [Ident («namespace».Short (implode (lit "v77"))),
                                                          Con none
                                                            [Log Orelse
                                                                (Ident («namespace».Short (implode (lit "v84"))))
                                                                (Ident («namespace».Short (implode (lit "v79")))),
                                                              Con
                                                                (some
                                                                  («namespace».Long (implode (lit "explorerProg"))
                                                                    («namespace».Short (implode (lit "Let")))))
                                                                [Ident («namespace».Short (implode (lit "v90"))),
                                                                  Con (some («namespace».Short (implode (lit "Some"))))
                                                                    [Ident («namespace».Short (implode (lit "v76")))],
                                                                  Ident («namespace».Short (implode (lit "v83"))),
                                                                  Ident
                                                                    («namespace».Short
                                                                      (implode (lit "v73")))]]]))))))])]))])])),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                  [Pvar (implode (lit "v106")), Pvar (implode (lit "v105")), Pvar (implode (lit "v104")),
                    Pvar (implode (lit "v103"))],
                Let (some (implode (lit "v102")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v104")))])
                  (Mat (Ident («namespace».Short (implode (lit "v102"))))
                    [(Pcon none [Pvar (implode (lit "v101")), Pvar (implode (lit "v100"))],
                        Mat (Ident («namespace».Short (implode (lit "v100"))))
                          [(Pcon none [Pvar (implode (lit "v99")), Pvar (implode (lit "v98"))],
                              Let (some (implode (lit "v97")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                        Ident («namespace».Short (implode (lit "v158")))],
                                    Ident («namespace».Short (implode (lit "v103")))])
                                (Mat (Ident («namespace».Short (implode (lit "v97"))))
                                  [(Pcon none [Pvar (implode (lit "v96")), Pvar (implode (lit "v95"))],
                                      Mat (Ident («namespace».Short (implode (lit "v95"))))
                                        [(Pcon none [Pvar (implode (lit "v94")), Pvar (implode (lit "v93"))],
                                            Let (some (implode (lit "v91")))
                                              (Mat (Ident («namespace».Short (implode (lit "v105"))))
                                                [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                                                    ast.Lit (IntLit (int_of_num 0))),
                                                  (Pcon (some («namespace».Short (implode (lit "Some"))))
                                                      [Pvar (implode (lit "v92"))],
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_pattern_dec_name_to_num"))),
                                                        Ident («namespace».Short (implode (lit "v92")))])])
                                              (Con none
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "max"))),
                                                          Ident («namespace».Short (implode (lit "v101")))],
                                                      App Opapp
                                                        [App Opapp
                                                            [Ident («namespace».Short (implode (lit "max"))),
                                                              Ident («namespace».Short (implode (lit "v96")))],
                                                          Ident («namespace».Short (implode (lit "v91")))]],
                                                  Con none
                                                    [Log Orelse (Ident («namespace».Short (implode (lit "v99"))))
                                                        (Ident («namespace».Short (implode (lit "v94")))),
                                                      Con
                                                        (some
                                                          («namespace».Long (implode (lit "explorerProg"))
                                                            («namespace».Short (implode (lit "Let")))))
                                                        [Ident («namespace».Short (implode (lit "v106"))),
                                                          Ident («namespace».Short (implode (lit "v105"))),
                                                          Ident («namespace».Short (implode (lit "v98"))),
                                                          Ident
                                                            («namespace».Short (implode (lit "v93")))]]]))])]))])])),
              (Pcon
                  (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                  [Pvar (implode (lit "v150")), Pvar (implode (lit "v149")), Pvar (implode (lit "v148"))],
                Let (some (implode (lit "v142")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
                          Fun (implode (lit "v147"))
                            (Mat (Ident («namespace».Short (implode (lit "v147"))))
                              [(Pcon none [Pvar (implode (lit "v146")), Pvar (implode (lit "v145"))],
                                  Mat (Ident («namespace».Short (implode (lit "v145"))))
                                    [(Pcon none [Pvar (implode (lit "v144")), Pvar (implode (lit "v143"))],
                                        Con none
                                          [Ident («namespace».Short (implode (lit "v146"))),
                                            Con none
                                              [Ident («namespace».Short (implode (lit "v144"))),
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "flat_pattern_compile_exp"))),
                                                        Ident («namespace».Short (implode (lit "v158")))],
                                                    Ident («namespace».Short (implode (lit "v143")))]]])])])],
                      Ident («namespace».Short (implode (lit "v149")))])
                  (Let (some (implode (lit "v141")))
                    (App Opapp
                      [App Opapp
                          [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                            Ident («namespace».Short (implode (lit "v158")))],
                        Ident («namespace».Short (implode (lit "v148")))])
                    (Mat (Ident («namespace».Short (implode (lit "v141"))))
                      [(Pcon none [Pvar (implode (lit "v140")), Pvar (implode (lit "v139"))],
                          Mat (Ident («namespace».Short (implode (lit "v139"))))
                            [(Pcon none [Pvar (implode (lit "v138")), Pvar (implode (lit "v137"))],
                                Let (some (implode (lit "v127")))
                                  (App Opapp
                                    [Ident
                                        («namespace».Long (implode (lit "from_wordProg"))
                                          («namespace».Short (implode (lit "rich_list_max_list")))),
                                      App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v136"))
                                                (Mat (Ident («namespace».Short (implode (lit "v136"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v135")), Pvar (implode (lit "v134"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v134"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v133")),
                                                                Pvar (implode (lit "v132"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v132"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v131")),
                                                                      Pvar (implode (lit "v130"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v130"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v129")),
                                                                            Pvar (implode (lit "v128"))],
                                                                        Ident
                                                                          («namespace».Short
                                                                            (implode (lit "v131"))))])])])])],
                                          Ident («namespace».Short (implode (lit "v142")))]])
                                  (Let (some (implode (lit "v117")))
                                    (App Opapp
                                      [App Opapp
                                          [Ident
                                              («namespace».Long (implode (lit "List"))
                                                («namespace».Short (implode (lit "exists")))),
                                            Fun (implode (lit "v126"))
                                              (Mat (Ident («namespace».Short (implode (lit "v126"))))
                                                [(Pcon none [Pvar (implode (lit "v125")), Pvar (implode (lit "v124"))],
                                                    Mat (Ident («namespace».Short (implode (lit "v124"))))
                                                      [(Pcon none
                                                            [Pvar (implode (lit "v123")), Pvar (implode (lit "v122"))],
                                                          Mat (Ident («namespace».Short (implode (lit "v122"))))
                                                            [(Pcon none
                                                                  [Pvar (implode (lit "v121")),
                                                                    Pvar (implode (lit "v120"))],
                                                                Mat (Ident («namespace».Short (implode (lit "v120"))))
                                                                  [(Pcon none
                                                                        [Pvar (implode (lit "v119")),
                                                                          Pvar (implode (lit "v118"))],
                                                                      Ident
                                                                        («namespace».Short
                                                                          (implode (lit "v119"))))])])])])],
                                        Ident («namespace».Short (implode (lit "v142")))])
                                    (Let (some (implode (lit "v107")))
                                      (App Opapp
                                        [App Opapp
                                            [Ident
                                                («namespace».Long (implode (lit "List"))
                                                  («namespace».Short (implode (lit "map")))),
                                              Fun (implode (lit "v116"))
                                                (Mat (Ident («namespace».Short (implode (lit "v116"))))
                                                  [(Pcon none
                                                        [Pvar (implode (lit "v115")), Pvar (implode (lit "v114"))],
                                                      Mat (Ident («namespace».Short (implode (lit "v114"))))
                                                        [(Pcon none
                                                              [Pvar (implode (lit "v113")),
                                                                Pvar (implode (lit "v112"))],
                                                            Mat (Ident («namespace».Short (implode (lit "v112"))))
                                                              [(Pcon none
                                                                    [Pvar (implode (lit "v111")),
                                                                      Pvar (implode (lit "v110"))],
                                                                  Mat (Ident («namespace».Short (implode (lit "v110"))))
                                                                    [(Pcon none
                                                                          [Pvar (implode (lit "v109")),
                                                                            Pvar (implode (lit "v108"))],
                                                                        Con none
                                                                          [Ident
                                                                              («namespace».Short
                                                                                (implode (lit "v115"))),
                                                                            Con none
                                                                              [Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v113"))),
                                                                                Ident
                                                                                  («namespace».Short
                                                                                    (implode (lit "v108")))]])])])])])],
                                          Ident («namespace».Short (implode (lit "v142")))])
                                      (Con none
                                        [App Opapp
                                            [App Opapp
                                                [Ident («namespace».Short (implode (lit "max"))),
                                                  Ident («namespace».Short (implode (lit "v140")))],
                                              Ident («namespace».Short (implode (lit "v127")))],
                                          Con none
                                            [Log Orelse (Ident («namespace».Short (implode (lit "v117"))))
                                                (Ident («namespace».Short (implode (lit "v138")))),
                                              Con
                                                (some
                                                  («namespace».Long (implode (lit "explorerProg"))
                                                    («namespace».Short (implode (lit "Letrec")))))
                                                [Ident («namespace».Short (implode (lit "v150"))),
                                                  Ident («namespace».Short (implode (lit "v107"))),
                                                  Ident («namespace».Short (implode (lit "v137")))]]]))))])]))),
              (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                  [Pvar (implode (lit "v157")), Pvar (implode (lit "v156"))],
                Let (some (implode (lit "v155")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v158")))],
                      Ident («namespace».Short (implode (lit "v156")))])
                  (Mat (Ident («namespace».Short (implode (lit "v155"))))
                    [(Pcon none [Pvar (implode (lit "v154")), Pvar (implode (lit "v153"))],
                        Mat (Ident («namespace».Short (implode (lit "v153"))))
                          [(Pcon none [Pvar (implode (lit "v152")), Pvar (implode (lit "v151"))],
                              Con none
                                [Ident («namespace».Short (implode (lit "v154"))),
                                  Con none
                                    [Ident («namespace».Short (implode (lit "v152"))),
                                      Con
                                        (some
                                          («namespace».Long (implode (lit "explorerProg"))
                                            («namespace».Short (implode (lit "Tick")))))
                                        [Ident («namespace».Short (implode (lit "v157"))),
                                          Ident («namespace».Short (implode (lit "v151")))]]])])]))])),
      (implode (lit "flat_pattern_compile_exps"), implode (lit "v13"),
        Fun (implode (lit "v14"))
          (Mat (Ident («namespace».Short (implode (lit "v14"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
                Let (some (implode (lit "v10")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))])
                  (Mat (Ident («namespace».Short (implode (lit "v10"))))
                    [(Pcon none [Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
                        Mat (Ident («namespace».Short (implode (lit "v8"))))
                          [(Pcon none [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
                              Let (some (implode (lit "v5")))
                                (App Opapp
                                  [App Opapp
                                      [Ident («namespace».Short (implode (lit "flat_pattern_compile_exps"))),
                                        Ident («namespace».Short (implode (lit "v13")))],
                                    Ident («namespace».Short (implode (lit "v11")))])
                                (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                      Mat (Ident («namespace».Short (implode (lit "v3"))))
                                        [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                            Con none
                                              [App Opapp
                                                  [App Opapp
                                                      [Ident («namespace».Short (implode (lit "max"))),
                                                        Ident («namespace».Short (implode (lit "v9")))],
                                                    Ident («namespace».Short (implode (lit "v4")))],
                                                Con none
                                                  [Log Orelse (Ident («namespace».Short (implode (lit "v7"))))
                                                      (Ident («namespace».Short (implode (lit "v2")))),
                                                    Con (some («namespace».Short (implode (lit "::"))))
                                                      [Ident («namespace».Short (implode (lit "v6"))),
                                                        Ident («namespace».Short (implode (lit "v1")))]]])])]))])]))])),
      (implode (lit "flat_pattern_compile_match"), implode (lit "v16"),
        Fun (implode (lit "v17"))
          (Mat (Ident («namespace».Short (implode (lit "v17"))))
            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                Con none
                  [ast.Lit (IntLit (int_of_num 0)),
                    Con none
                      [App (Test (Compare Lt) IntT) [ast.Lit (IntLit (int_of_num 0)), ast.Lit (IntLit (int_of_num 0))],
                        Con (some («namespace».Short (implode (lit "[]")))) []]]),
              (Pcon (some («namespace».Short (implode (lit "::"))))
                  [Pvar (implode (lit "v15")), Pvar (implode (lit "v14"))],
                Mat (Ident («namespace».Short (implode (lit "v15"))))
                  [(Pcon none [Pvar (implode (lit "v13")), Pvar (implode (lit "v12"))],
                      Let (some (implode (lit "v11")))
                        (App Opapp
                          [App Opapp
                              [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                                Ident («namespace».Short (implode (lit "v16")))],
                            Ident («namespace».Short (implode (lit "v12")))])
                        (Mat (Ident («namespace».Short (implode (lit "v11"))))
                          [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                              Mat (Ident («namespace».Short (implode (lit "v9"))))
                                [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                                    Let (some (implode (lit "v6")))
                                      (App Opapp
                                        [Ident («namespace».Short (implode (lit "flat_pattern_max_dec_name"))),
                                          App Opapp
                                            [Ident («namespace».Short (implode (lit "flatlang_pat_bindings"))),
                                              Ident («namespace».Short (implode (lit "v13")))]])
                                      (Let (some (implode (lit "v5")))
                                        (App Opapp
                                          [App Opapp
                                              [Ident («namespace».Short (implode (lit "flat_pattern_compile_match"))),
                                                Ident («namespace».Short (implode (lit "v16")))],
                                            Ident («namespace».Short (implode (lit "v14")))])
                                        (Mat (Ident («namespace».Short (implode (lit "v5"))))
                                          [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                              Mat (Ident («namespace».Short (implode (lit "v3"))))
                                                [(Pcon none [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
                                                    Con none
                                                      [App Opapp
                                                          [App Opapp
                                                              [Ident («namespace».Short (implode (lit "max"))),
                                                                Ident («namespace».Short (implode (lit "v10")))],
                                                            App Opapp
                                                              [App Opapp
                                                                  [Ident («namespace».Short (implode (lit "max"))),
                                                                    Ident («namespace».Short (implode (lit "v6")))],
                                                                Ident («namespace».Short (implode (lit "v4")))]],
                                                        Con none
                                                          [Log Orelse (Ident («namespace».Short (implode (lit "v8"))))
                                                              (Ident («namespace».Short (implode (lit "v2")))),
                                                            Con (some («namespace».Short (implode (lit "::"))))
                                                              [Con none
                                                                  [Ident («namespace».Short (implode (lit "v13"))),
                                                                    Ident («namespace».Short (implode (lit "v7")))],
                                                                Ident
                                                                  («namespace».Short
                                                                    (implode (lit "v1")))]]])])])))])]))])]))]
    (implode (lit "flat_pattern_compile_match"))

/- HOL4: from_cakeProg_env_194 =
  write «flat_pattern_compile_exp» flat_pattern_compile_exp_v
    (write «flat_pattern_compile_exps» flat_pattern_compile_exps_v
       (write «flat_pattern_compile_match» flat_pattern_compile_match_v from_cakeProg_env_193)) -/
def from_cakeProg_env_194 : sem_env v :=
  write (implode (lit "flat_pattern_compile_exp")) flat_pattern_compile_exp_v
    (write (implode (lit "flat_pattern_compile_exps")) flat_pattern_compile_exps_v
      (write (implode (lit "flat_pattern_compile_match")) flat_pattern_compile_match_v from_cakeProg_env_193))

/- HOL4: flat_pattern_compile_dec_v =
  Closure (merge_env from_cakeProg_env_194 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (App Opapp
          [Var (Short «snd»);
           App Opapp
             [Var (Short «snd»);
              App Opapp [App Opapp [Var (Short «flat_pattern_compile_exp»); Var (Short «v1»)]; Var (Short «v2»)]]])) -/
def flat_pattern_compile_dec_v : v :=
  Closure (merge_env from_cakeProg_env_194 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (App Opapp
        [Ident («namespace».Short (implode (lit "snd"))),
          App Opapp
            [Ident («namespace».Short (implode (lit "snd"))),
              App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_pattern_compile_exp"))),
                      Ident («namespace».Short (implode (lit "v1")))],
                  Ident («namespace».Short (implode (lit "v2")))]]]))

/- HOL4: from_cakeProg_env_195 = write «flat_pattern_compile_dec» flat_pattern_compile_dec_v from_cakeProg_env_194 -/
def from_cakeProg_env_195 : sem_env v :=
  write (implode (lit "flat_pattern_compile_dec")) flat_pattern_compile_dec_v from_cakeProg_env_194

/- HOL4: flat_ticks_remove_ticks_exp_v =
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(«flat_ticks_remove_ticks_exp»,«v35»,
      Mat (Var (Short «v35»))
        [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Raise»)))
            [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Handle»)))
            [Var (Short «v5»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v4»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v7»); Var (Short «v6»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Long «explorerProg» (Short «Con»)))
            [Var (Short «v10»); Var (Short «v9»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v8»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v12»); Var (Short «v11»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Long «explorerProg» (Short «Fun»)))
            [Var (Short «v15»); Var (Short «v14»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v13»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «App»)))
            [Var (Short «v18»); Var (Short «v17»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v16»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Long «explorerProg» (Short «If»)))
            [Var (Short «v22»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v21»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v20»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v19»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Mat»)))
            [Var (Short «v25»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v24»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v23»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
          Con (SOME (Long «explorerProg» (Short «Let»)))
            [Var (Short «v29»); Var (Short «v28»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v27»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v26»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v32»; Pvar «v31»; Pvar «v30»],
          Con (SOME (Long «explorerProg» (Short «Letrec»)))
            [Var (Short «v32»); App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v31»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v30»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v34»; Pvar «v33»],
          App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v33»)])]);
     («flat_ticks_remove_ticks_exps»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v1»)]])]);
     («flat_ticks_remove_ticks_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]];
                 App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]])])]);
     («flat_ticks_remove_ticks_funs»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con NONE
                       [Var (Short «v4»);
                        Con NONE
                          [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]];
                     App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v5»)]])])])])]
    «flat_ticks_remove_ticks_exp» -/
def flat_ticks_remove_ticks_exp_v : v :=
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_ticks_remove_ticks_exp"), implode (lit "v35"),
        Mat (Ident («namespace».Short (implode (lit "v35"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v13")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Ident («namespace».Short (implode (lit "v18"))), Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v16")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                  Pvar (implode (lit "v19"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Ident («namespace».Short (implode (lit "v22"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v21")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v20")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v19")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v25"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v24")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v23")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Ident («namespace».Short (implode (lit "v29"))), Ident («namespace».Short (implode (lit "v28"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v27")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v26")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Ident («namespace».Short (implode (lit "v32"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                      Ident («namespace».Short (implode (lit "v31")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v30")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                  Ident («namespace».Short (implode (lit "v33")))])]),
      (implode (lit "flat_ticks_remove_ticks_exps"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "flat_ticks_remove_ticks_pes"), implode (lit "v5"),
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
                              [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "flat_ticks_remove_ticks_funs"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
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
                                        [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "flat_ticks_remove_ticks_exp"))

/- HOL4: flat_ticks_remove_ticks_exps_v =
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(«flat_ticks_remove_ticks_exp»,«v35»,
      Mat (Var (Short «v35»))
        [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Raise»)))
            [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Handle»)))
            [Var (Short «v5»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v4»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v7»); Var (Short «v6»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Long «explorerProg» (Short «Con»)))
            [Var (Short «v10»); Var (Short «v9»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v8»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v12»); Var (Short «v11»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Long «explorerProg» (Short «Fun»)))
            [Var (Short «v15»); Var (Short «v14»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v13»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «App»)))
            [Var (Short «v18»); Var (Short «v17»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v16»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Long «explorerProg» (Short «If»)))
            [Var (Short «v22»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v21»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v20»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v19»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Mat»)))
            [Var (Short «v25»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v24»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v23»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
          Con (SOME (Long «explorerProg» (Short «Let»)))
            [Var (Short «v29»); Var (Short «v28»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v27»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v26»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v32»; Pvar «v31»; Pvar «v30»],
          Con (SOME (Long «explorerProg» (Short «Letrec»)))
            [Var (Short «v32»); App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v31»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v30»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v34»; Pvar «v33»],
          App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v33»)])]);
     («flat_ticks_remove_ticks_exps»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v1»)]])]);
     («flat_ticks_remove_ticks_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]];
                 App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]])])]);
     («flat_ticks_remove_ticks_funs»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con NONE
                       [Var (Short «v4»);
                        Con NONE
                          [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]];
                     App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v5»)]])])])])]
    «flat_ticks_remove_ticks_exps» -/
def flat_ticks_remove_ticks_exps_v : v :=
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_ticks_remove_ticks_exp"), implode (lit "v35"),
        Mat (Ident («namespace».Short (implode (lit "v35"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v13")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Ident («namespace».Short (implode (lit "v18"))), Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v16")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                  Pvar (implode (lit "v19"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Ident («namespace».Short (implode (lit "v22"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v21")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v20")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v19")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v25"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v24")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v23")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Ident («namespace».Short (implode (lit "v29"))), Ident («namespace».Short (implode (lit "v28"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v27")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v26")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Ident («namespace».Short (implode (lit "v32"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                      Ident («namespace».Short (implode (lit "v31")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v30")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                  Ident («namespace».Short (implode (lit "v33")))])]),
      (implode (lit "flat_ticks_remove_ticks_exps"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "flat_ticks_remove_ticks_pes"), implode (lit "v5"),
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
                              [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "flat_ticks_remove_ticks_funs"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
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
                                        [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "flat_ticks_remove_ticks_exps"))

/- HOL4: flat_ticks_remove_ticks_funs_v =
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(«flat_ticks_remove_ticks_exp»,«v35»,
      Mat (Var (Short «v35»))
        [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Raise»)))
            [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Handle»)))
            [Var (Short «v5»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v4»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v7»); Var (Short «v6»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Long «explorerProg» (Short «Con»)))
            [Var (Short «v10»); Var (Short «v9»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v8»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v12»); Var (Short «v11»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Long «explorerProg» (Short «Fun»)))
            [Var (Short «v15»); Var (Short «v14»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v13»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «App»)))
            [Var (Short «v18»); Var (Short «v17»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v16»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Long «explorerProg» (Short «If»)))
            [Var (Short «v22»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v21»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v20»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v19»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Mat»)))
            [Var (Short «v25»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v24»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v23»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
          Con (SOME (Long «explorerProg» (Short «Let»)))
            [Var (Short «v29»); Var (Short «v28»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v27»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v26»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v32»; Pvar «v31»; Pvar «v30»],
          Con (SOME (Long «explorerProg» (Short «Letrec»)))
            [Var (Short «v32»); App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v31»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v30»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v34»; Pvar «v33»],
          App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v33»)])]);
     («flat_ticks_remove_ticks_exps»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v1»)]])]);
     («flat_ticks_remove_ticks_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]];
                 App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]])])]);
     («flat_ticks_remove_ticks_funs»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con NONE
                       [Var (Short «v4»);
                        Con NONE
                          [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]];
                     App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v5»)]])])])])]
    «flat_ticks_remove_ticks_funs» -/
def flat_ticks_remove_ticks_funs_v : v :=
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_ticks_remove_ticks_exp"), implode (lit "v35"),
        Mat (Ident («namespace».Short (implode (lit "v35"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v13")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Ident («namespace».Short (implode (lit "v18"))), Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v16")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                  Pvar (implode (lit "v19"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Ident («namespace».Short (implode (lit "v22"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v21")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v20")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v19")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v25"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v24")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v23")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Ident («namespace».Short (implode (lit "v29"))), Ident («namespace».Short (implode (lit "v28"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v27")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v26")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Ident («namespace».Short (implode (lit "v32"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                      Ident («namespace».Short (implode (lit "v31")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v30")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                  Ident («namespace».Short (implode (lit "v33")))])]),
      (implode (lit "flat_ticks_remove_ticks_exps"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "flat_ticks_remove_ticks_pes"), implode (lit "v5"),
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
                              [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "flat_ticks_remove_ticks_funs"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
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
                                        [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "flat_ticks_remove_ticks_funs"))

/- HOL4: flat_ticks_remove_ticks_pes_v =
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(«flat_ticks_remove_ticks_exp»,«v35»,
      Mat (Var (Short «v35»))
        [(Pcon (SOME (Long «explorerProg» (Short «Raise»))) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Long «explorerProg» (Short «Raise»)))
            [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Handle»))) [Pvar «v5»; Pvar «v4»; Pvar «v3»],
          Con (SOME (Long «explorerProg» (Short «Handle»)))
            [Var (Short «v5»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v4»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Lit»))) [Pvar «v7»; Pvar «v6»],
          Con (SOME (Long «explorerProg» (Short «Lit»))) [Var (Short «v7»); Var (Short «v6»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Con»))) [Pvar «v10»; Pvar «v9»; Pvar «v8»],
          Con (SOME (Long «explorerProg» (Short «Con»)))
            [Var (Short «v10»); Var (Short «v9»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v8»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Var_local»))) [Pvar «v12»; Pvar «v11»],
          Con (SOME (Long «explorerProg» (Short «Var_local»))) [Var (Short «v12»); Var (Short «v11»)]);
         (Pcon (SOME (Long «explorerProg» (Short «Fun»))) [Pvar «v15»; Pvar «v14»; Pvar «v13»],
          Con (SOME (Long «explorerProg» (Short «Fun»)))
            [Var (Short «v15»); Var (Short «v14»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v13»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «App»))) [Pvar «v18»; Pvar «v17»; Pvar «v16»],
          Con (SOME (Long «explorerProg» (Short «App»)))
            [Var (Short «v18»); Var (Short «v17»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v16»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «If»))) [Pvar «v22»; Pvar «v21»; Pvar «v20»; Pvar «v19»],
          Con (SOME (Long «explorerProg» (Short «If»)))
            [Var (Short «v22»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v21»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v20»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v19»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Mat»))) [Pvar «v25»; Pvar «v24»; Pvar «v23»],
          Con (SOME (Long «explorerProg» (Short «Mat»)))
            [Var (Short «v25»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v24»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v23»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Let»))) [Pvar «v29»; Pvar «v28»; Pvar «v27»; Pvar «v26»],
          Con (SOME (Long «explorerProg» (Short «Let»)))
            [Var (Short «v29»); Var (Short «v28»);
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v27»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v26»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Letrec»))) [Pvar «v32»; Pvar «v31»; Pvar «v30»],
          Con (SOME (Long «explorerProg» (Short «Letrec»)))
            [Var (Short «v32»); App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v31»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v30»)]]);
         (Pcon (SOME (Long «explorerProg» (Short «Tick»))) [Pvar «v34»; Pvar «v33»],
          App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v33»)])]);
     («flat_ticks_remove_ticks_exps»,«v3»,
      Mat (Var (Short «v3»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v2»; Pvar «v1»],
          Con (SOME (Short «::»))
            [App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v2»)];
             App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v1»)]])]);
     («flat_ticks_remove_ticks_pes»,«v5»,
      Mat (Var (Short «v5»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v4»; Pvar «v3»],
          Mat (Var (Short «v4»))
            [(Pcon NONE [Pvar «v2»; Pvar «v1»],
              Con (SOME (Short «::»))
                [Con NONE [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]];
                 App Opapp [Var (Short «flat_ticks_remove_ticks_pes»); Var (Short «v3»)]])])]);
     («flat_ticks_remove_ticks_funs»,«v7»,
      Mat (Var (Short «v7»))
        [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «[]»)) []);
         (Pcon (SOME (Short «::»)) [Pvar «v6»; Pvar «v5»],
          Mat (Var (Short «v6»))
            [(Pcon NONE [Pvar «v4»; Pvar «v3»],
              Mat (Var (Short «v3»))
                [(Pcon NONE [Pvar «v2»; Pvar «v1»],
                  Con (SOME (Short «::»))
                    [Con NONE
                       [Var (Short «v4»);
                        Con NONE
                          [Var (Short «v2»); App Opapp [Var (Short «flat_ticks_remove_ticks_exp»); Var (Short «v1»)]]];
                     App Opapp [Var (Short «flat_ticks_remove_ticks_funs»); Var (Short «v5»)]])])])])]
    «flat_ticks_remove_ticks_pes» -/
def flat_ticks_remove_ticks_pes_v : v :=
  Recclosure (merge_env from_cakeProg_env_195 (merge_env from_flatProg_env_54 init_env))
    [(implode (lit "flat_ticks_remove_ticks_exp"), implode (lit "v35"),
        Mat (Ident («namespace».Short (implode (lit "v35"))))
          [(Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Raise")))))
                [Ident («namespace».Short (implode (lit "v2"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v1")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Pvar (implode (lit "v5")), Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Handle")))))
                [Ident («namespace».Short (implode (lit "v5"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v4")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v3")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Pvar (implode (lit "v7")), Pvar (implode (lit "v6"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Lit")))))
                [Ident («namespace».Short (implode (lit "v7"))), Ident («namespace».Short (implode (lit "v6")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Pvar (implode (lit "v10")), Pvar (implode (lit "v9")), Pvar (implode (lit "v8"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Con")))))
                [Ident («namespace».Short (implode (lit "v10"))), Ident («namespace».Short (implode (lit "v9"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v8")))]]),
            (Pcon
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Pvar (implode (lit "v12")), Pvar (implode (lit "v11"))],
              Con
                (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                [Ident («namespace».Short (implode (lit "v12"))), Ident («namespace».Short (implode (lit "v11")))]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Pvar (implode (lit "v15")), Pvar (implode (lit "v14")), Pvar (implode (lit "v13"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Fun")))))
                [Ident («namespace».Short (implode (lit "v15"))), Ident («namespace».Short (implode (lit "v14"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v13")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Pvar (implode (lit "v18")), Pvar (implode (lit "v17")), Pvar (implode (lit "v16"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
                [Ident («namespace».Short (implode (lit "v18"))), Ident («namespace».Short (implode (lit "v17"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v16")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Pvar (implode (lit "v22")), Pvar (implode (lit "v21")), Pvar (implode (lit "v20")),
                  Pvar (implode (lit "v19"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "If")))))
                [Ident («namespace».Short (implode (lit "v22"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v21")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v20")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v19")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Pvar (implode (lit "v25")), Pvar (implode (lit "v24")), Pvar (implode (lit "v23"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Mat")))))
                [Ident («namespace».Short (implode (lit "v25"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v24")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                      Ident («namespace».Short (implode (lit "v23")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Pvar (implode (lit "v29")), Pvar (implode (lit "v28")), Pvar (implode (lit "v27")),
                  Pvar (implode (lit "v26"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
                [Ident («namespace».Short (implode (lit "v29"))), Ident («namespace».Short (implode (lit "v28"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v27")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v26")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Pvar (implode (lit "v32")), Pvar (implode (lit "v31")), Pvar (implode (lit "v30"))],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Letrec")))))
                [Ident («namespace».Short (implode (lit "v32"))),
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                      Ident («namespace».Short (implode (lit "v31")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v30")))]]),
            (Pcon (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Tick")))))
                [Pvar (implode (lit "v34")), Pvar (implode (lit "v33"))],
              App Opapp
                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                  Ident («namespace».Short (implode (lit "v33")))])]),
      (implode (lit "flat_ticks_remove_ticks_exps"), implode (lit "v3"),
        Mat (Ident («namespace».Short (implode (lit "v3"))))
          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
              Con (some («namespace».Short (implode (lit "[]")))) []),
            (Pcon (some («namespace».Short (implode (lit "::"))))
                [Pvar (implode (lit "v2")), Pvar (implode (lit "v1"))],
              Con (some («namespace».Short (implode (lit "::"))))
                [App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                      Ident («namespace».Short (implode (lit "v2")))],
                  App Opapp
                    [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
                      Ident («namespace».Short (implode (lit "v1")))]])]),
      (implode (lit "flat_ticks_remove_ticks_pes"), implode (lit "v5"),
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
                              [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                Ident («namespace».Short (implode (lit "v1")))]],
                        App Opapp
                          [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_pes"))),
                            Ident («namespace».Short (implode (lit "v3")))]])])]),
      (implode (lit "flat_ticks_remove_ticks_funs"), implode (lit "v7"),
        Mat (Ident («namespace».Short (implode (lit "v7"))))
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
                                        [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exp"))),
                                          Ident («namespace».Short (implode (lit "v1")))]]],
                              App Opapp
                                [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_funs"))),
                                  Ident («namespace».Short (implode (lit "v5")))]])])])])]
    (implode (lit "flat_ticks_remove_ticks_pes"))

/- HOL4: from_cakeProg_env_196 =
  write «flat_ticks_remove_ticks_exp» flat_ticks_remove_ticks_exp_v
    (write «flat_ticks_remove_ticks_exps» flat_ticks_remove_ticks_exps_v
       (write «flat_ticks_remove_ticks_pes» flat_ticks_remove_ticks_pes_v
          (write «flat_ticks_remove_ticks_funs» flat_ticks_remove_ticks_funs_v from_cakeProg_env_195))) -/
def from_cakeProg_env_196 : sem_env v :=
  write (implode (lit "flat_ticks_remove_ticks_exp")) flat_ticks_remove_ticks_exp_v
    (write (implode (lit "flat_ticks_remove_ticks_exps")) flat_ticks_remove_ticks_exps_v
      (write (implode (lit "flat_ticks_remove_ticks_pes")) flat_ticks_remove_ticks_pes_v
        (write (implode (lit "flat_ticks_remove_ticks_funs")) flat_ticks_remove_ticks_funs_v from_cakeProg_env_195)))

/- HOL4: flat_ticks_remove_ticks_decs_v =
  Closure (merge_env from_cakeProg_env_196 (merge_env from_flatProg_env_54 init_env)) «v1»
    (App Opapp [Var (Short «flat_ticks_remove_ticks_exps»); Var (Short «v1»)]) -/
def flat_ticks_remove_ticks_decs_v : v :=
  Closure (merge_env from_cakeProg_env_196 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (App Opapp
      [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_exps"))),
        Ident («namespace».Short (implode (lit "v1")))])

/- HOL4: from_cakeProg_env_197 =
  write «flat_ticks_remove_ticks_decs» flat_ticks_remove_ticks_decs_v from_cakeProg_env_196 -/
def from_cakeProg_env_197 : sem_env v :=
  write (implode (lit "flat_ticks_remove_ticks_decs")) flat_ticks_remove_ticks_decs_v from_cakeProg_env_196

/- HOL4: source_to_flat_compile_flat_v =
  Closure (merge_env from_cakeProg_env_197 (merge_env from_flatProg_env_54 init_env)) «v2»
    (Fun «v1»
       (App Opapp
          [App Opapp
             [Var (Long «List» (Short «map»)); App Opapp [Var (Short «flat_pattern_compile_dec»); Var (Short «v2»)]];
           App Opapp [Var (Short «flat_ticks_remove_ticks_decs»); Var (Short «v1»)]])) -/
def source_to_flat_compile_flat_v : v :=
  Closure (merge_env from_cakeProg_env_197 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v2"))
    (Fun (implode (lit "v1"))
      (App Opapp
        [App Opapp
            [Ident («namespace».Long (implode (lit "List")) («namespace».Short (implode (lit "map")))),
              App Opapp
                [Ident («namespace».Short (implode (lit "flat_pattern_compile_dec"))),
                  Ident («namespace».Short (implode (lit "v2")))]],
          App Opapp
            [Ident («namespace».Short (implode (lit "flat_ticks_remove_ticks_decs"))),
              Ident («namespace».Short (implode (lit "v1")))]]))

/- HOL4: from_cakeProg_env_198 = write «source_to_flat_compile_flat» source_to_flat_compile_flat_v from_cakeProg_env_197 -/
def from_cakeProg_env_198 : sem_env v :=
  write (implode (lit "source_to_flat_compile_flat")) source_to_flat_compile_flat_v from_cakeProg_env_197

/- HOL4: source_to_flat_compile_v =
  Closure (merge_env from_cakeProg_env_198 (merge_env from_flatProg_env_54 init_env)) «v5»
    (Fun «v6»
       (Let (SOME «v4»)
          (App Opapp [App Opapp [Var (Short «source_to_flat_compile_prog»); Var (Short «v5»)]; Var (Short «v6»)])
          (Mat (Var (Short «v4»))
             [(Pcon NONE [Pvar «v3»; Pvar «v2»],
               Let (SOME «v1»)
                 (App Opapp
                    [App Opapp
                       [Var (Short «source_to_flat_compile_flat»);
                        App Opapp
                          [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefpattern_cfg»));
                           Var (Short «v3»)]]; Var (Short «v2»)]) (Con NONE [Var (Short «v3»); Var (Short «v1»)]))]))) -/
def source_to_flat_compile_v : v :=
  Closure (merge_env from_cakeProg_env_198 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v5"))
    (Fun (implode (lit "v6"))
      (Let (some (implode (lit "v4")))
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "source_to_flat_compile_prog"))),
                Ident («namespace».Short (implode (lit "v5")))],
            Ident («namespace».Short (implode (lit "v6")))])
        (Mat (Ident («namespace».Short (implode (lit "v4"))))
          [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
              Let (some (implode (lit "v1")))
                (App Opapp
                  [App Opapp
                      [Ident («namespace».Short (implode (lit "source_to_flat_compile_flat"))),
                        App Opapp
                          [Ident
                              («namespace».Long (implode (lit "from_labProg"))
                                («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefpattern_cfg")))),
                            Ident («namespace».Short (implode (lit "v3")))]],
                    Ident («namespace».Short (implode (lit "v2")))])
                (Con none
                  [Ident («namespace».Short (implode (lit "v3"))), Ident («namespace».Short (implode (lit "v1")))]))])))

/- HOL4: from_cakeProg_env_199 = write «source_to_flat_compile» source_to_flat_compile_v from_cakeProg_env_198 -/
def from_cakeProg_env_199 : sem_env v :=
  write (implode (lit "source_to_flat_compile")) source_to_flat_compile_v from_cakeProg_env_198

/- HOL4: source_to_flat_lookup_env_id_v =
  Closure (merge_env from_cakeProg_env_199 (merge_env from_flatProg_env_54 init_env)) «v3»
    (Fun «v4»
       (Mat
          (App Opapp
             [App Opapp [Var (Short «sptree_lookup»); App Opapp [Var (Short «fst»); Var (Short «v3»)]];
              App Opapp
                [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironment_storeseldefenv_gens»));
                 Var (Short «v4»)]])
          [(Pcon (SOME (Short «None»)) [],Var (Short «source_to_flat_empty_env»));
           (Pcon (SOME (Short «Some»)) [Pvar «v2»],
            Mat
              (App Opapp
                 [App Opapp [Var (Short «sptree_lookup»); App Opapp [Var (Short «snd»); Var (Short «v3»)]];
                  Var (Short «v2»)])
              [(Pcon (SOME (Short «None»)) [],Var (Short «source_to_flat_empty_env»));
               (Pcon (SOME (Short «Some»)) [Pvar «v1»],Var (Short «v1»))])])) -/
def source_to_flat_lookup_env_id_v : v :=
  Closure (merge_env from_cakeProg_env_199 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v3"))
    (Fun (implode (lit "v4"))
      (Mat
        (App Opapp
          [App Opapp
              [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                App Opapp
                  [Ident («namespace».Short (implode (lit "fst"))), Ident («namespace».Short (implode (lit "v3")))]],
            App Opapp
              [Ident
                  («namespace».Long (implode (lit "from_labProg"))
                    («namespace».Short (implode (lit "source_to_flat_recordtypeenvironment_storeseldefenv_gens")))),
                Ident («namespace».Short (implode (lit "v4")))]])
        [(Pcon (some («namespace».Short (implode (lit "None")))) [],
            Ident («namespace».Short (implode (lit "source_to_flat_empty_env")))),
          (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v2"))],
            Mat
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "sptree_lookup"))),
                      App Opapp
                        [Ident («namespace».Short (implode (lit "snd"))),
                          Ident («namespace».Short (implode (lit "v3")))]],
                  Ident («namespace».Short (implode (lit "v2")))])
              [(Pcon (some («namespace».Short (implode (lit "None")))) [],
                  Ident («namespace».Short (implode (lit "source_to_flat_empty_env")))),
                (Pcon (some («namespace».Short (implode (lit "Some")))) [Pvar (implode (lit "v1"))],
                  Ident («namespace».Short (implode (lit "v1"))))])]))

/- HOL4: from_cakeProg_env_200 =
  write «source_to_flat_lookup_env_id» source_to_flat_lookup_env_id_v from_cakeProg_env_199 -/
def from_cakeProg_env_200 : sem_env v :=
  write (implode (lit "source_to_flat_lookup_env_id")) source_to_flat_lookup_env_id_v from_cakeProg_env_199

/- HOL4: source_to_flat_store_env_id_v =
  Closure (merge_env from_cakeProg_env_200 (merge_env from_flatProg_env_54 init_env)) «v1»
    (Fun «v2»
       (Con (SOME (Long «explorerProg» (Short «Let»)))
          [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Con (SOME (Short «Some»)) [Lit (StrLit «r»)];
           Con (SOME (Long «explorerProg» (Short «App»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
              Con (SOME (Long «explorerProg» (Short «Globalvarlookup»))) [Lit (IntLit 0)]; Con (SOME (Short «[]»)) []];
           Con (SOME (Long «explorerProg» (Short «App»)))
             [Con (SOME (Long «explorerProg» (Short «None_1»))) [];
              Con (SOME (Long «explorerProg» (Short «Src»))) [Con (SOME (Long «Ast» (Short «Opassign»))) []];
              Con (SOME (Short «::»))
                [Con (SOME (Long «explorerProg» (Short «Var_local»)))
                   [Con (SOME (Long «explorerProg» (Short «None_1»))) []; Lit (StrLit «r»)];
                 Con (SOME (Short «::»))
                   [App Opapp
                      [App Opapp [Var (Short «source_to_flat_env_id_tuple»); Var (Short «v1»)]; Var (Short «v2»)];
                    Con (SOME (Short «[]»)) []]]]])) -/
def source_to_flat_store_env_id_v : v :=
  Closure (merge_env from_cakeProg_env_200 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v1"))
    (Fun (implode (lit "v2"))
      (Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Let")))))
        [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1"))))) [],
          Con (some («namespace».Short (implode (lit "Some")))) [ast.Lit (StrLit (implode (lit "r")))],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Con
                (some
                  («namespace».Long (implode (lit "explorerProg"))
                    («namespace».Short (implode (lit "Globalvarlookup")))))
                [ast.Lit (IntLit (int_of_num 0))],
              Con (some («namespace».Short (implode (lit "[]")))) []],
          Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "App")))))
            [Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "None_1")))))
                [],
              Con (some («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Src")))))
                [Con (some («namespace».Long (implode (lit "Ast")) («namespace».Short (implode (lit "Opassign"))))) []],
              Con (some («namespace».Short (implode (lit "::"))))
                [Con
                    (some
                      («namespace».Long (implode (lit "explorerProg")) («namespace».Short (implode (lit "Var_local")))))
                    [Con
                        (some
                          («namespace».Long (implode (lit "explorerProg"))
                            («namespace».Short (implode (lit "None_1")))))
                        [],
                      ast.Lit (StrLit (implode (lit "r")))],
                  Con (some («namespace».Short (implode (lit "::"))))
                    [App Opapp
                        [App Opapp
                            [Ident («namespace».Short (implode (lit "source_to_flat_env_id_tuple"))),
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v2")))],
                      Con (some («namespace».Short (implode (lit "[]")))) []]]]]))

/- HOL4: from_cakeProg_env_201 = write «source_to_flat_store_env_id» source_to_flat_store_env_id_v from_cakeProg_env_200 -/
def from_cakeProg_env_201 : sem_env v :=
  write (implode (lit "source_to_flat_store_env_id")) source_to_flat_store_env_id_v from_cakeProg_env_200

/- HOL4: source_to_flat_inc_compile_prog_v =
  Closure (merge_env from_cakeProg_env_201 (merge_env from_flatProg_env_54 init_env)) «v15»
    (Fun «v14»
       (Fun «v16»
          (Let (SOME «v13»)
             (App Opapp
                [App Opapp [Var (Short «source_to_flat_lookup_env_id»); Var (Short «v15»)];
                 App Opapp
                   [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefenvs»)); Var (Short «v14»)]])
             (Let (SOME «v12»)
                (Con (SOME (Short «Recordtypeenvironment_generation_store»))
                   [Lit (IntLit 0);
                    App Opapp
                      [Var (Long «from_labProg» (Short «source_to_flat_recordtypeenvironment_storeseldefnext»));
                       App Opapp
                         [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefenvs»));
                          Var (Short «v14»)]]; Con (SOME (Short «Ln»)) []])
                (Let (SOME «v11»)
                   (App Opapp
                      [App Opapp
                         [App Opapp
                            [App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «source_to_flat_compile_decs»); Con (SOME (Short «[]»)) []];
                                   Lit (IntLit 1)];
                                App Opapp
                                  [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefnext»));
                                   Var (Short «v14»)]]; Var (Short «v13»)]; Var (Short «v12»)]; Var (Short «v16»)])
                   (Mat (Var (Short «v11»))
                      [(Pcon NONE [Pvar «v10»; Pvar «v9»],
                        Mat (Var (Short «v9»))
                          [(Pcon NONE [Pvar «v8»; Pvar «v7»],
                            Mat (Var (Short «v7»))
                              [(Pcon NONE [Pvar «v6»; Pvar «v5»],
                                Mat (Var (Short «v5»))
                                  [(Pcon NONE [Pvar «v4»; Pvar «v3»],
                                    Let (SOME «v2»)
                                      (App Opapp
                                         [App Opapp
                                            [App Opapp
                                               [Var (Short «sptree_insert_1»);
                                                App Opapp
                                                  [Var
                                                     (Short
                                                        «source_to_flat_recordtypeenvironment_generation_storeseldefnext»);
                                                   Var (Short «v4»)]];
                                             App Opapp
                                               [App Opapp [Var (Short «source_to_flat_extend_env»); Var (Short «v6»)];
                                                Var (Short «v13»)]];
                                          App Opapp
                                            [Var
                                               (Short «source_to_flat_recordtypeenvironment_generation_storeseldefenvs»);
                                             Var (Short «v4»)]])
                                      (Let (SOME «v1»)
                                         (Con (SOME (Long «from_labProg» (Short «Recordtypeenvironment_store»)))
                                            [App (Arith Add IntT)
                                               [App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short «source_to_flat_recordtypeenvironment_storeseldefnext»));
                                                   App Opapp
                                                     [Var
                                                        (Long «from_labProg»
                                                           (Short «source_to_flat_recordtypeconfigseldefenvs»));
                                                      Var (Short «v14»)]]; Lit (IntLit 1)];
                                             App Opapp
                                               [App Opapp
                                                  [App Opapp
                                                     [Var (Short «sptree_insert_1»);
                                                      App Opapp
                                                        [Var
                                                           (Long «from_labProg»
                                                              (Short
                                                                 «source_to_flat_recordtypeenvironment_storeseldefnext»));
                                                         App Opapp
                                                           [Var
                                                              (Long «from_labProg»
                                                                 (Short «source_to_flat_recordtypeconfigseldefenvs»));
                                                            Var (Short «v14»)]]]; Var (Short «v2»)];
                                                App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short
                                                           «source_to_flat_recordtypeenvironment_storeseldefenv_gens»));
                                                   App Opapp
                                                     [Var
                                                        (Long «from_labProg»
                                                           (Short «source_to_flat_recordtypeconfigseldefenvs»));
                                                      Var (Short «v14»)]]]])
                                         (Con NONE
                                            [App Opapp
                                               [App Opapp
                                                  [Var
                                                     (Long «from_labProg»
                                                        (Short «source_to_flat_recordtypeconfigseldefnext_fupd»));
                                                   App Opapp [Var (Short «const»); Var (Short «v8»)]];
                                                App Opapp
                                                  [App Opapp
                                                     [Var
                                                        (Long «from_labProg»
                                                           (Short «source_to_flat_recordtypeconfigseldefenvs_fupd»));
                                                      App Opapp [Var (Short «const»); Var (Short «v1»)]];
                                                   Var (Short «v14»)]];
                                             App ListAppend
                                               [Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «source_to_flat_glob_alloc»); Var (Short «v8»)];
                                                      Var (Short «v14»)]; Var (Short «v3»)];
                                                Con (SOME (Short «::»))
                                                  [App Opapp
                                                     [App Opapp
                                                        [Var (Short «source_to_flat_store_env_id»);
                                                         App Opapp
                                                           [Var
                                                              (Short
                                                                 «source_to_flat_recordtypeenvironment_generation_storeseldefgeneration»);
                                                            Var (Short «v4»)]];
                                                      App Opapp
                                                        [Var
                                                           (Short
                                                              «source_to_flat_recordtypeenvironment_generation_storeseldefnext»);
                                                         Var (Short «v4»)]]; Con (SOME (Short «[]»)) []]]])))])])])])))))) -/
def source_to_flat_inc_compile_prog_v : v :=
  Closure (merge_env from_cakeProg_env_201 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v15"))
    (Fun (implode (lit "v14"))
      (Fun (implode (lit "v16"))
        (Let (some (implode (lit "v13")))
          (App Opapp
            [App Opapp
                [Ident («namespace».Short (implode (lit "source_to_flat_lookup_env_id"))),
                  Ident («namespace».Short (implode (lit "v15")))],
              App Opapp
                [Ident
                    («namespace».Long (implode (lit "from_labProg"))
                      («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefenvs")))),
                  Ident («namespace».Short (implode (lit "v14")))]])
          (Let (some (implode (lit "v12")))
            (Con (some («namespace».Short (implode (lit "Recordtypeenvironment_generation_store"))))
              [ast.Lit (IntLit (int_of_num 0)),
                App Opapp
                  [Ident
                      («namespace».Long (implode (lit "from_labProg"))
                        («namespace».Short (implode (lit "source_to_flat_recordtypeenvironment_storeseldefnext")))),
                    App Opapp
                      [Ident
                          («namespace».Long (implode (lit "from_labProg"))
                            («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefenvs")))),
                        Ident («namespace».Short (implode (lit "v14")))]],
                Con (some («namespace».Short (implode (lit "Ln")))) []])
            (Let (some (implode (lit "v11")))
              (App Opapp
                [App Opapp
                    [App Opapp
                        [App Opapp
                            [App Opapp
                                [App Opapp
                                    [Ident («namespace».Short (implode (lit "source_to_flat_compile_decs"))),
                                      Con (some («namespace».Short (implode (lit "[]")))) []],
                                  ast.Lit (IntLit (int_of_num 1))],
                              App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_labProg"))
                                      («namespace».Short (implode (lit "source_to_flat_recordtypeconfigseldefnext")))),
                                  Ident («namespace».Short (implode (lit "v14")))]],
                          Ident («namespace».Short (implode (lit "v13")))],
                      Ident («namespace».Short (implode (lit "v12")))],
                  Ident («namespace».Short (implode (lit "v16")))])
              (Mat (Ident («namespace».Short (implode (lit "v11"))))
                [(Pcon none [Pvar (implode (lit "v10")), Pvar (implode (lit "v9"))],
                    Mat (Ident («namespace».Short (implode (lit "v9"))))
                      [(Pcon none [Pvar (implode (lit "v8")), Pvar (implode (lit "v7"))],
                          Mat (Ident («namespace».Short (implode (lit "v7"))))
                            [(Pcon none [Pvar (implode (lit "v6")), Pvar (implode (lit "v5"))],
                                Mat (Ident («namespace».Short (implode (lit "v5"))))
                                  [(Pcon none [Pvar (implode (lit "v4")), Pvar (implode (lit "v3"))],
                                      Let (some (implode (lit "v2")))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                    App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode
                                                              (lit
                                                                "source_to_flat_recordtypeenvironment_generation_storeseldefnext"))),
                                                        Ident («namespace».Short (implode (lit "v4")))]],
                                                App Opapp
                                                  [App Opapp
                                                      [Ident
                                                          («namespace».Short
                                                            (implode (lit "source_to_flat_extend_env"))),
                                                        Ident («namespace».Short (implode (lit "v6")))],
                                                    Ident («namespace».Short (implode (lit "v13")))]],
                                            App Opapp
                                              [Ident
                                                  («namespace».Short
                                                    (implode
                                                      (lit
                                                        "source_to_flat_recordtypeenvironment_generation_storeseldefenvs"))),
                                                Ident («namespace».Short (implode (lit "v4")))]])
                                        (Let (some (implode (lit "v1")))
                                          (Con
                                            (some
                                              («namespace».Long (implode (lit "from_labProg"))
                                                («namespace».Short (implode (lit "Recordtypeenvironment_store")))))
                                            [App (Arith ast.Add IntT)
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit
                                                                "source_to_flat_recordtypeenvironment_storeseldefnext")))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit "source_to_flat_recordtypeconfigseldefenvs")))),
                                                          Ident («namespace».Short (implode (lit "v14")))]],
                                                  ast.Lit (IntLit (int_of_num 1))],
                                              App Opapp
                                                [App Opapp
                                                    [App Opapp
                                                        [Ident («namespace».Short (implode (lit "sptree_insert_1"))),
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Long (implode (lit "from_labProg"))
                                                                  («namespace».Short
                                                                    (implode
                                                                      (lit
                                                                        "source_to_flat_recordtypeenvironment_storeseldefnext")))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Long (implode (lit "from_labProg"))
                                                                      («namespace».Short
                                                                        (implode
                                                                          (lit
                                                                            "source_to_flat_recordtypeconfigseldefenvs")))),
                                                                  Ident («namespace».Short (implode (lit "v14")))]]],
                                                      Ident («namespace».Short (implode (lit "v2")))],
                                                  App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit
                                                                "source_to_flat_recordtypeenvironment_storeseldefenv_gens")))),
                                                      App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit "source_to_flat_recordtypeconfigseldefenvs")))),
                                                          Ident («namespace».Short (implode (lit "v14")))]]]])
                                          (Con none
                                            [App Opapp
                                                [App Opapp
                                                    [Ident
                                                        («namespace».Long (implode (lit "from_labProg"))
                                                          («namespace».Short
                                                            (implode
                                                              (lit "source_to_flat_recordtypeconfigseldefnext_fupd")))),
                                                      App Opapp
                                                        [Ident («namespace».Short (implode (lit "const"))),
                                                          Ident («namespace».Short (implode (lit "v8")))]],
                                                  App Opapp
                                                    [App Opapp
                                                        [Ident
                                                            («namespace».Long (implode (lit "from_labProg"))
                                                              («namespace».Short
                                                                (implode
                                                                  (lit
                                                                    "source_to_flat_recordtypeconfigseldefenvs_fupd")))),
                                                          App Opapp
                                                            [Ident («namespace».Short (implode (lit "const"))),
                                                              Ident («namespace».Short (implode (lit "v1")))]],
                                                      Ident («namespace».Short (implode (lit "v14")))]],
                                              App ListAppend
                                                [Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_to_flat_glob_alloc"))),
                                                              Ident («namespace».Short (implode (lit "v8")))],
                                                          Ident («namespace».Short (implode (lit "v14")))],
                                                      Ident («namespace».Short (implode (lit "v3")))],
                                                  Con (some («namespace».Short (implode (lit "::"))))
                                                    [App Opapp
                                                        [App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode (lit "source_to_flat_store_env_id"))),
                                                              App Opapp
                                                                [Ident
                                                                    («namespace».Short
                                                                      (implode
                                                                        (lit
                                                                          "source_to_flat_recordtypeenvironment_generation_storeseldefgeneration"))),
                                                                  Ident («namespace».Short (implode (lit "v4")))]],
                                                          App Opapp
                                                            [Ident
                                                                («namespace».Short
                                                                  (implode
                                                                    (lit
                                                                      "source_to_flat_recordtypeenvironment_generation_storeseldefnext"))),
                                                              Ident («namespace».Short (implode (lit "v4")))]],
                                                      Con (some («namespace».Short (implode (lit "[]"))))
                                                        []]]])))])])])]))))))

/- HOL4: from_cakeProg_env_202 =
  write «source_to_flat_inc_compile_prog» source_to_flat_inc_compile_prog_v from_cakeProg_env_201 -/
def from_cakeProg_env_202 : sem_env v :=
  write (implode (lit "source_to_flat_inc_compile_prog")) source_to_flat_inc_compile_prog_v from_cakeProg_env_201

/- HOL4: source_to_flat_inc_compile_v =
  Closure (merge_env from_cakeProg_env_202 (merge_env from_flatProg_env_54 init_env)) «v6»
    (Fun «v5»
       (Fun «v7»
          (Let (SOME «v4»)
             (App Opapp
                [App Opapp
                   [App Opapp [Var (Short «source_to_flat_inc_compile_prog»); Var (Short «v6»)]; Var (Short «v5»)];
                 Var (Short «v7»)])
             (Mat (Var (Short «v4»))
                [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                  Let (SOME «v1»)
                    (App Opapp
                       [App Opapp
                          [Var (Short «source_to_flat_compile_flat»);
                           App Opapp
                             [Var (Long «from_labProg» (Short «source_to_flat_recordtypeconfigseldefpattern_cfg»));
                              Var (Short «v3»)]]; Var (Short «v2»)]) (Con NONE [Var (Short «v3»); Var (Short «v1»)]))])))) -/
def source_to_flat_inc_compile_v : v :=
  Closure (merge_env from_cakeProg_env_202 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v6"))
    (Fun (implode (lit "v5"))
      (Fun (implode (lit "v7"))
        (Let (some (implode (lit "v4")))
          (App Opapp
            [App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_flat_inc_compile_prog"))),
                      Ident («namespace».Short (implode (lit "v6")))],
                  Ident («namespace».Short (implode (lit "v5")))],
              Ident («namespace».Short (implode (lit "v7")))])
          (Mat (Ident («namespace».Short (implode (lit "v4"))))
            [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                Let (some (implode (lit "v1")))
                  (App Opapp
                    [App Opapp
                        [Ident («namespace».Short (implode (lit "source_to_flat_compile_flat"))),
                          App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short
                                    (implode (lit "source_to_flat_recordtypeconfigseldefpattern_cfg")))),
                              Ident («namespace».Short (implode (lit "v3")))]],
                      Ident («namespace».Short (implode (lit "v2")))])
                  (Con none
                    [Ident («namespace».Short (implode (lit "v3"))),
                      Ident («namespace».Short (implode (lit "v1")))]))]))))

/- HOL4: from_cakeProg_env_203 = write «source_to_flat_inc_compile» source_to_flat_inc_compile_v from_cakeProg_env_202 -/
def from_cakeProg_env_203 : sem_env v :=
  write (implode (lit "source_to_flat_inc_compile")) source_to_flat_inc_compile_v from_cakeProg_env_202

/- HOL4: backend_from_source_v =
  Closure (merge_env from_cakeProg_env_203 (merge_env from_flatProg_env_54 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (Let (SOME «v6») (App Opapp [Var (Short «source_eval_init_compile_decs»); Var (Short «v9»)])
             (Let (SOME «v5») (App Opapp [Var (Short «source_to_source_compile»); Var (Short «v6»)])
                (Let (SOME «v4»)
                   (App Opapp
                      [App Opapp
                         [Var (Short «source_to_flat_compile»);
                          App Opapp
                            [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefsource_conf»));
                             Var (Short «v8»)]]; Var (Short «v5»)])
                   (Mat (Var (Short «v4»))
                      [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                        Let (SOME «v1»)
                          (App Opapp
                             [App Opapp
                                [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefsource_conf_fupd»));
                                 App Opapp [Var (Short «const»); Var (Short «v3»)]]; Var (Short «v8»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Long «from_flatProg» (Short «backend_from_flat»)); Var (Short «v7»)];
                                 Var (Short «v1»)]; Var (Short «v2»)]))])))))) -/
def backend_from_source_v : v :=
  Closure (merge_env from_cakeProg_env_203 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (Let (some (implode (lit "v6")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "source_eval_init_compile_decs"))),
              Ident («namespace».Short (implode (lit "v9")))])
          (Let (some (implode (lit "v5")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "source_to_source_compile"))),
                Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v4")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_flat_compile"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "backend_recordtypeconfigseldefsource_conf")))),
                          Ident («namespace».Short (implode (lit "v8")))]],
                  Ident («namespace».Short (implode (lit "v5")))])
              (Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Let (some (implode (lit "v1")))
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "backend_recordtypeconfigseldefsource_conf_fupd")))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "const"))),
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Ident («namespace».Short (implode (lit "v8")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_flatProg"))
                                      («namespace».Short (implode (lit "backend_from_flat")))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v2")))]))]))))))

/- HOL4: from_cakeProg_env_204 = write «backend_from_source» backend_from_source_v from_cakeProg_env_203 -/
def from_cakeProg_env_204 : sem_env v :=
  write (implode (lit "backend_from_source")) backend_from_source_v from_cakeProg_env_203

/- HOL4: backend_compile_v =
  Closure (merge_env from_cakeProg_env_204 (merge_env from_flatProg_env_54 init_env)) «v7»
    (Fun «v8»
       (Fun «v9»
          (Let (SOME «v6») (App Opapp [Var (Short «source_eval_init_compile_decs»); Var (Short «v9»)])
             (Let (SOME «v5») (App Opapp [Var (Short «source_to_source_compile»); Var (Short «v6»)])
                (Let (SOME «v4»)
                   (App Opapp
                      [App Opapp
                         [Var (Short «source_to_flat_compile»);
                          App Opapp
                            [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefsource_conf»));
                             Var (Short «v8»)]]; Var (Short «v5»)])
                   (Mat (Var (Short «v4»))
                      [(Pcon NONE [Pvar «v3»; Pvar «v2»],
                        Let (SOME «v1»)
                          (App Opapp
                             [App Opapp
                                [Var (Long «from_labProg» (Short «backend_recordtypeconfigseldefsource_conf_fupd»));
                                 App Opapp [Var (Short «const»); Var (Short «v3»)]]; Var (Short «v8»)])
                          (App Opapp
                             [App Opapp
                                [App Opapp [Var (Long «from_flatProg» (Short «backend_from_flat»)); Var (Short «v7»)];
                                 Var (Short «v1»)]; Var (Short «v2»)]))])))))) -/
def backend_compile_v : v :=
  Closure (merge_env from_cakeProg_env_204 (merge_env from_flatProg_env_54 init_env)) (implode (lit "v7"))
    (Fun (implode (lit "v8"))
      (Fun (implode (lit "v9"))
        (Let (some (implode (lit "v6")))
          (App Opapp
            [Ident («namespace».Short (implode (lit "source_eval_init_compile_decs"))),
              Ident («namespace».Short (implode (lit "v9")))])
          (Let (some (implode (lit "v5")))
            (App Opapp
              [Ident («namespace».Short (implode (lit "source_to_source_compile"))),
                Ident («namespace».Short (implode (lit "v6")))])
            (Let (some (implode (lit "v4")))
              (App Opapp
                [App Opapp
                    [Ident («namespace».Short (implode (lit "source_to_flat_compile"))),
                      App Opapp
                        [Ident
                            («namespace».Long (implode (lit "from_labProg"))
                              («namespace».Short (implode (lit "backend_recordtypeconfigseldefsource_conf")))),
                          Ident («namespace».Short (implode (lit "v8")))]],
                  Ident («namespace».Short (implode (lit "v5")))])
              (Mat (Ident («namespace».Short (implode (lit "v4"))))
                [(Pcon none [Pvar (implode (lit "v3")), Pvar (implode (lit "v2"))],
                    Let (some (implode (lit "v1")))
                      (App Opapp
                        [App Opapp
                            [Ident
                                («namespace».Long (implode (lit "from_labProg"))
                                  («namespace».Short (implode (lit "backend_recordtypeconfigseldefsource_conf_fupd")))),
                              App Opapp
                                [Ident («namespace».Short (implode (lit "const"))),
                                  Ident («namespace».Short (implode (lit "v3")))]],
                          Ident («namespace».Short (implode (lit "v8")))])
                      (App Opapp
                        [App Opapp
                            [App Opapp
                                [Ident
                                    («namespace».Long (implode (lit "from_flatProg"))
                                      («namespace».Short (implode (lit "backend_from_flat")))),
                                  Ident («namespace».Short (implode (lit "v7")))],
                              Ident («namespace».Short (implode (lit "v1")))],
                          Ident («namespace».Short (implode (lit "v2")))]))]))))))

/- HOL4: from_cakeProg_env_205 = write «backend_compile» backend_compile_v from_cakeProg_env_204 -/
def from_cakeProg_env_205 : sem_env v :=
  write (implode (lit "backend_compile")) backend_compile_v from_cakeProg_env_204

/- HOL4: ∀x_3_x1_1_ x_2_x1_2_ x_1_x1_3_ v.
    SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE (environment_generation_store x_3_x1_1_ x_2_x1_2_ x_1_x1_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «Recordtypeenvironment_generation_store» 158 0)) [v1_1; v1_2; v1_3] ∧
      NUM x_3_x1_1_ v1_1 ∧ NUM x_2_x1_2_ v1_2 ∧ SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE x_1_x1_3_ v1_3 -/
def SOURCE_TO_FLAT_ENVIRONMENT_GENERATION_STORE_TYPE : environment_generation_store → semanticPrimitives.v → Prop
  | { next := x_3_x1_1_, generation := x_2_x1_2_, envs := x_1_x1_3_ }, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "Recordtypeenvironment_generation_store")) 158 0)) [v1_1, v1_2, v1_3] ∧
        NUM x_3_x1_1_ v1_1 ∧ NUM x_2_x1_2_ v1_2 ∧ SPTREE_SPT_TYPE SOURCE_TO_FLAT_ENVIRONMENT_TYPE x_1_x1_3_ v1_3

/- HOL4: ∀x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_ v.
    SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE (Lift x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_) v ⇔
    ∃v1_1 v1_2 v1_3 v1_4.
      v = Conv (SOME (TypeStamp «Lift» 160 0)) [v1_1; v1_2; v1_3; v1_4] ∧ EXP_TYPE x_4_x1_1_ v1_1 ∧
      FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE x_3_x1_2_ v1_2 ∧ BOOL x_2_x1_3_ v1_3 ∧
      LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE x_1_x1_4_ v1_4 -/
def SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE : lift_tree → semanticPrimitives.v → Prop
  | Lift x_4_x1_1_ x_3_x1_2_ x_2_x1_3_ x_1_x1_4_, v =>
    ∃ v1_1 v1_2 v1_3 v1_4,
      v = Conv (some (TypeStamp (implode (lit "Lift")) 160 0)) [v1_1, v1_2, v1_3, v1_4] ∧
        EXP_TYPE x_4_x1_1_ v1_1 ∧
          FMAP_TYPE fast_compare STRING_TYPE UNIT_TYPE x_3_x1_2_ v1_2 ∧
            BOOL x_2_x1_3_ v1_3 ∧ LIST_TYPE SOURCE_LIFT_CONSTS_LIFT_TREE_TYPE x_1_x1_4_ v1_4

/- HOL4: (∀v. SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE KeepValue v ⇔ v = Conv (SOME (TypeStamp «Keepvalue» 161 0)) []) ∧
  (∀v. SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE LiftValues v ⇔ v = Conv (SOME (TypeStamp «Liftvalues» 161 1)) []) ∧
  ∀v. SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE LiftFunctions v ⇔ v = Conv (SOME (TypeStamp «Liftfunctions» 161 2)) [] -/
def SOURCE_LIFT_CONSTS_LIFT_MODE_TYPE : lift_mode → semanticPrimitives.v → Prop
  | KeepValue, v => v = Conv (some (TypeStamp (implode (lit "Keepvalue")) 161 0)) []
  | LiftValues, v => v = Conv (some (TypeStamp (implode (lit "Liftvalues")) 161 1)) []
  | LiftFunctions, v => v = Conv (some (TypeStamp (implode (lit "Liftfunctions")) 161 2)) []

/- HOL4: (∀v. PATTERN_SEMANTICS_PAT_TYPE Any v ⇔ v = Conv (SOME (TypeStamp «Any» 165 0)) []) ∧
  (∀x_2_x2_1_ x_1_x2_2_ v.
     PATTERN_SEMANTICS_PAT_TYPE (Cons x_2_x2_1_ x_1_x2_2_) v ⇔
     ∃v4_1 v4_2.
       v = Conv (SOME (TypeStamp «Cons» 165 1)) [v4_1; v4_2] ∧
       OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)))) x_2_x2_1_ v4_1 ∧
       LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE x_1_x2_2_ v4_2) ∧
  (∀x_4_x3_1_ x_3_x3_2_ v.
     PATTERN_SEMANTICS_PAT_TYPE (Or x_4_x3_1_ x_3_x3_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Or_1» 165 2)) [v3_1; v3_2] ∧ PATTERN_SEMANTICS_PAT_TYPE x_4_x3_1_ v3_1 ∧
       PATTERN_SEMANTICS_PAT_TYPE x_3_x3_2_ v3_2) ∧
  (∀x_5_x4_1_ v.
     PATTERN_SEMANTICS_PAT_TYPE (Lit x_5_x4_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Lit» 165 3)) [v2_1] ∧ LIT_TYPE x_5_x4_1_ v2_1) ∧
  ∀x_6_x5_1_ v.
    PATTERN_SEMANTICS_PAT_TYPE (Ref x_6_x5_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Ref» 165 4)) [v1_1] ∧ PATTERN_SEMANTICS_PAT_TYPE x_6_x5_1_ v1_1 -/
def PATTERN_SEMANTICS_PAT_TYPE : pattern_semantics.pat → semanticPrimitives.v → Prop
  | Any, v => v = Conv (some (TypeStamp (implode (lit "Any")) 165 0)) []
  | Cons x_2_x2_1_ x_1_x2_2_, v =>
    ∃ v4_1 v4_2,
      v = Conv (some (TypeStamp (implode (lit "Cons")) 165 1)) [v4_1, v4_2] ∧
        OPTION_TYPE (PAIR_TYPE NUM (OPTION_TYPE (LIST_TYPE (PAIR_TYPE NUM NUM)))) x_2_x2_1_ v4_1 ∧
          LIST_TYPE PATTERN_SEMANTICS_PAT_TYPE x_1_x2_2_ v4_2
  | pattern_semantics.pat.Or x_4_x3_1_ x_3_x3_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Or_1")) 165 2)) [v3_1, v3_2] ∧
        PATTERN_SEMANTICS_PAT_TYPE x_4_x3_1_ v3_1 ∧ PATTERN_SEMANTICS_PAT_TYPE x_3_x3_2_ v3_2
  | pattern_semantics.Lit x_5_x4_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Lit")) 165 3)) [v2_1] ∧ LIT_TYPE x_5_x4_1_ v2_1
  | Ref x_6_x5_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Ref")) 165 4)) [v1_1] ∧ PATTERN_SEMANTICS_PAT_TYPE x_6_x5_1_ v1_1

/- HOL4: (∀v. PATTERN_COMMON_POSITION_TYPE EmptyPos v ⇔ v = Conv (SOME (TypeStamp «Emptypos» 162 0)) []) ∧
  ∀x_2_x2_1_ x_1_x2_2_ v.
    PATTERN_COMMON_POSITION_TYPE (Pos x_2_x2_1_ x_1_x2_2_) v ⇔
    ∃v1_1 v1_2.
      v = Conv (SOME (TypeStamp «Pos» 162 1)) [v1_1; v1_2] ∧ NUM x_2_x2_1_ v1_1 ∧
      PATTERN_COMMON_POSITION_TYPE x_1_x2_2_ v1_2 -/
def PATTERN_COMMON_POSITION_TYPE : position → semanticPrimitives.v → Prop
  | EmptyPos, v => v = Conv (some (TypeStamp (implode (lit "Emptypos")) 162 0)) []
  | Pos x_2_x2_1_ x_1_x2_2_, v =>
    ∃ v1_1 v1_2,
      v = Conv (some (TypeStamp (implode (lit "Pos")) 162 1)) [v1_1, v1_2] ∧
        NUM x_2_x2_1_ v1_1 ∧ PATTERN_COMMON_POSITION_TYPE x_1_x2_2_ v1_2

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     PATTERN_SEMANTICS_DTEST_TYPE (TagLenEq x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v2_1 v2_2. v = Conv (SOME (TypeStamp «Tagleneq» 163 0)) [v2_1; v2_2] ∧ NUM x_2_x1_1_ v2_1 ∧ NUM x_1_x1_2_ v2_2) ∧
  ∀x_3_x2_1_ v.
    PATTERN_SEMANTICS_DTEST_TYPE (LitEq x_3_x2_1_) v ⇔
    ∃v1_1. v = Conv (SOME (TypeStamp «Liteq» 163 1)) [v1_1] ∧ LIT_TYPE x_3_x2_1_ v1_1 -/
def PATTERN_SEMANTICS_DTEST_TYPE : dTest → semanticPrimitives.v → Prop
  | TagLenEq x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Tagleneq")) 163 0)) [v2_1, v2_2] ∧ NUM x_2_x1_1_ v2_1 ∧ NUM x_1_x1_2_ v2_2
  | LitEq x_3_x2_1_, v =>
    ∃ v1_1, v = Conv (some (TypeStamp (implode (lit "Liteq")) 163 1)) [v1_1] ∧ LIT_TYPE x_3_x2_1_ v1_1

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     PATTERN_SEMANTICS_DGUARD_TYPE (PosTest x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v5_1 v5_2.
       v = Conv (SOME (TypeStamp «Postest» 164 0)) [v5_1; v5_2] ∧ PATTERN_COMMON_POSITION_TYPE x_2_x1_1_ v5_1 ∧
       PATTERN_SEMANTICS_DTEST_TYPE x_1_x1_2_ v5_2) ∧
  (∀x_3_x2_1_ v.
     PATTERN_SEMANTICS_DGUARD_TYPE (Not x_3_x2_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Not» 164 1)) [v4_1] ∧ PATTERN_SEMANTICS_DGUARD_TYPE x_3_x2_1_ v4_1) ∧
  (∀x_5_x3_1_ x_4_x3_2_ v.
     PATTERN_SEMANTICS_DGUARD_TYPE (Conj x_5_x3_1_ x_4_x3_2_) v ⇔
     ∃v3_1 v3_2.
       v = Conv (SOME (TypeStamp «Conj» 164 2)) [v3_1; v3_2] ∧ PATTERN_SEMANTICS_DGUARD_TYPE x_5_x3_1_ v3_1 ∧
       PATTERN_SEMANTICS_DGUARD_TYPE x_4_x3_2_ v3_2) ∧
  (∀x_7_x4_1_ x_6_x4_2_ v.
     PATTERN_SEMANTICS_DGUARD_TYPE (Disj x_7_x4_1_ x_6_x4_2_) v ⇔
     ∃v2_1 v2_2.
       v = Conv (SOME (TypeStamp «Disj» 164 3)) [v2_1; v2_2] ∧ PATTERN_SEMANTICS_DGUARD_TYPE x_7_x4_1_ v2_1 ∧
       PATTERN_SEMANTICS_DGUARD_TYPE x_6_x4_2_ v2_2) ∧
  ∀v. PATTERN_SEMANTICS_DGUARD_TYPE True v ⇔ v = Conv (SOME (TypeStamp «True_1» 164 4)) [] -/
def PATTERN_SEMANTICS_DGUARD_TYPE : dGuard → semanticPrimitives.v → Prop
  | PosTest x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v5_1 v5_2,
      v = Conv (some (TypeStamp (implode (lit "Postest")) 164 0)) [v5_1, v5_2] ∧
        PATTERN_COMMON_POSITION_TYPE x_2_x1_1_ v5_1 ∧ PATTERN_SEMANTICS_DTEST_TYPE x_1_x1_2_ v5_2
  | dGuard.Not x_3_x2_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Not")) 164 1)) [v4_1] ∧ PATTERN_SEMANTICS_DGUARD_TYPE x_3_x2_1_ v4_1
  | Conj x_5_x3_1_ x_4_x3_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Conj")) 164 2)) [v3_1, v3_2] ∧
        PATTERN_SEMANTICS_DGUARD_TYPE x_5_x3_1_ v3_1 ∧ PATTERN_SEMANTICS_DGUARD_TYPE x_4_x3_2_ v3_2
  | Disj x_7_x4_1_ x_6_x4_2_, v =>
    ∃ v2_1 v2_2,
      v = Conv (some (TypeStamp (implode (lit "Disj")) 164 3)) [v2_1, v2_2] ∧
        PATTERN_SEMANTICS_DGUARD_TYPE x_7_x4_1_ v2_1 ∧ PATTERN_SEMANTICS_DGUARD_TYPE x_6_x4_2_ v2_2
  | dGuard.True, v => v = Conv (some (TypeStamp (implode (lit "True_1")) 164 4)) []

/- HOL4: (∀x_1_x1_1_ v.
     PATTERN_SEMANTICS_DTREE_TYPE (Leaf x_1_x1_1_) v ⇔
     ∃v4_1. v = Conv (SOME (TypeStamp «Leaf» 166 0)) [v4_1] ∧ NUM x_1_x1_1_ v4_1) ∧
  (∀v. PATTERN_SEMANTICS_DTREE_TYPE Fail v ⇔ v = Conv (SOME (TypeStamp «Fail_2» 166 1)) []) ∧
  (∀v. PATTERN_SEMANTICS_DTREE_TYPE TypeFail v ⇔ v = Conv (SOME (TypeStamp «Typefail» 166 2)) []) ∧
  ∀x_4_x4_1_ x_3_x4_2_ x_2_x4_3_ v.
    PATTERN_SEMANTICS_DTREE_TYPE (If x_4_x4_1_ x_3_x4_2_ x_2_x4_3_) v ⇔
    ∃v1_1 v1_2 v1_3.
      v = Conv (SOME (TypeStamp «If» 166 3)) [v1_1; v1_2; v1_3] ∧ PATTERN_SEMANTICS_DGUARD_TYPE x_4_x4_1_ v1_1 ∧
      PATTERN_SEMANTICS_DTREE_TYPE x_3_x4_2_ v1_2 ∧ PATTERN_SEMANTICS_DTREE_TYPE x_2_x4_3_ v1_3 -/
def PATTERN_SEMANTICS_DTREE_TYPE : dTree → semanticPrimitives.v → Prop
  | Leaf x_1_x1_1_, v =>
    ∃ v4_1, v = Conv (some (TypeStamp (implode (lit "Leaf")) 166 0)) [v4_1] ∧ NUM x_1_x1_1_ v4_1
  | Fail, v => v = Conv (some (TypeStamp (implode (lit "Fail_2")) 166 1)) []
  | TypeFail, v => v = Conv (some (TypeStamp (implode (lit "Typefail")) 166 2)) []
  | dTree.If x_4_x4_1_ x_3_x4_2_ x_2_x4_3_, v =>
    ∃ v1_1 v1_2 v1_3,
      v = Conv (some (TypeStamp (implode (lit "If")) 166 3)) [v1_1, v1_2, v1_3] ∧
        PATTERN_SEMANTICS_DGUARD_TYPE x_4_x4_1_ v1_1 ∧
          PATTERN_SEMANTICS_DTREE_TYPE x_3_x4_2_ v1_2 ∧ PATTERN_SEMANTICS_DTREE_TYPE x_2_x4_3_ v1_3

/- HOL4: (∀x_2_x1_1_ x_1_x1_2_ v.
     PATTERN_EXH_CTOR_TYPE (TagC x_2_x1_1_ x_1_x1_2_) v ⇔
     ∃v3_1 v3_2. v = Conv (SOME (TypeStamp «Tagc» 167 0)) [v3_1; v3_2] ∧ NUM x_2_x1_1_ v3_1 ∧ NUM x_1_x1_2_ v3_2) ∧
  (∀x_3_x2_1_ v.
     PATTERN_EXH_CTOR_TYPE (TupC x_3_x2_1_) v ⇔
     ∃v2_1. v = Conv (SOME (TypeStamp «Tupc» 167 1)) [v2_1] ∧ NUM x_3_x2_1_ v2_1) ∧
  ∀v. PATTERN_EXH_CTOR_TYPE RefC v ⇔ v = Conv (SOME (TypeStamp «Refc» 167 2)) [] -/
def PATTERN_EXH_CTOR_TYPE : ctor → semanticPrimitives.v → Prop
  | TagC x_2_x1_1_ x_1_x1_2_, v =>
    ∃ v3_1 v3_2,
      v = Conv (some (TypeStamp (implode (lit "Tagc")) 167 0)) [v3_1, v3_2] ∧ NUM x_2_x1_1_ v3_1 ∧ NUM x_1_x1_2_ v3_2
  | TupC x_3_x2_1_, v =>
    ∃ v2_1, v = Conv (some (TypeStamp (implode (lit "Tupc")) 167 1)) [v2_1] ∧ NUM x_3_x2_1_ v2_1
  | RefC, v => v = Conv (some (TypeStamp (implode (lit "Refc")) 167 2)) []

/- HOL4: from_cakeProg_env_206 = write_mod «from_cakeProg» from_cakeProg_env_205 from_flatProg_env_54 -/
def from_cakeProg_env_206 : sem_env v :=
  write_mod (implode (lit "from_cakeProg")) from_cakeProg_env_205 from_flatProg_env_54

end from_cakeProg
