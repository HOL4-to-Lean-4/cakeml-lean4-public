import CakeML.Prelude.M21LibraryB
import CakeML.Basis.Pure.Mlstring
import CakeML.Basis.Pure.Mlint
import CakeML.Compiler.Scheme.Proofs.SchemeToCakeEnvDefs
import CakeML.Compiler.Scheme.SchemeAstDefs
import CakeML.Compiler.Scheme.SchemeSemantics
import CakeML.Compiler.Scheme.SchemeToCake
import CakeML.Compiler.Scheme.Proofs.SchemeSemanticsPropsDefs
import CakeML.Semantics.Ast
import CakeML.Semantics.Evaluate
import CakeML.Semantics.Proofs.EvaluateProps
import CakeML.Translator.MlProg
import CakeML.Semantics.SemanticPrimitives
import CakeML.Semantics.Namespace
import CakeML.Semantics.PrimTypes
import CakeML.Semantics.Proofs.NamespaceProps

noncomputable section
open Classical
set_option linter.unusedVariables false

namespace scheme_to_cakeProof
open HOL
open ast (AallocFixed App Arith Asub Con Equality Fun IntLit IntT Let Mat Opapp Pany Pcon Pvar StrLit arith ast_t dec locs op pat prim_type)
open evaluate (evaluate)
open ml_prog (init_env)
open mlint (num_to_str)
open mlstring (implode mlstring strcat)
open scheme_ast (cont exp_size prim val)
open scheme_semantics (e_or_v store_entry)
open scheme_to_cake (cps_transform cps_transform_app cps_transform_letinit cps_transform_seq proc_ml refunc_set)
open scheme_to_cake_env (scheme_to_cake_env_env_1)
open semanticPrimitives (Closure Conv Litv Loc Recclosure Refv Rval TypeStamp Varray error_result result sem_env stamp state store_v v)

/- HOL4: ∀env dec env_cl.
    closure_in_env env dec env_cl ⇔
    case dec of
      Dlet v1 Pany e => ARB
    | Dlet v1 (Pvar x) e =>
      nsLookup env.v (Short x) =
      SOME
        (case evaluate <|clock := 0; next_type_stamp := 0; next_exn_stamp := 0|> env_cl [e] of
           (st',Rval []) => ARB
         | (st',Rval [v]) => v
         | (st',Rval (v::v9::v10)) => ARB
         | (st',Rerr v4) => ARB)
    | Dlet v1 (Plit v45) e => ARB
    | Dlet v1 (Pcon v47 v48) e => ARB
    | Dlet v1 (Pref v51) e => ARB
    | Dlet v1 (Pas v53 v54) e => ARB
    | Dlet v1 (Ptannot v57 v58) e => ARB
    | Dletrec v8 funs => EVERY (λ(f,_0,_1). nsLookup env.v (Short f) = SOME (Recclosure env_cl funs f)) funs
    | Dtype v12 v13 => ARB
    | Dtabbrev v16 v17 v18 v19 => ARB
    | Dexn v24 v25 v26 => ARB
    | Dmod v30 v31 => ARB
    | Dlocal v34 v35 => ARB
    | Denv v38 => ARB
    | Dopen v40 v41 => ARB -/
def closure_in_env (env : sem_env v) (dec : ast.dec) (env_cl : sem_env v) : Prop :=
  match dec with
  | .Dlet _ v5 e =>
    (match v5 with
    | .Pvar x =>
      («namespace».nsLookup (sem_env.v env) («namespace».Short x) =
        some
          (match
            evaluate { (ARB : state Unit) with clock := 0, next_type_stamp := 0, next_exn_stamp := 0 } env_cl [e] with
          | (_, v2) =>
            match v2 with
            | .Rval v3 =>
              (match v3 with
              | [] => ARB
              | v :: v7 =>
                match v7 with
                | [] => v
                | _ :: _ => ARB)
            | .Rerr _ => ARB))
    | _ => ARB)
  | .Dletrec _ funs =>
    EVERY
      (fun (f, (_, _)) => «namespace».nsLookup (sem_env.v env) («namespace».Short f) = some (Recclosure env_cl funs f))
      funs
  | _ => ARB

/- HOL4: scheme_cons_env = nsAppend scheme_to_cake_env_env_1.c init_env.c -/
def scheme_cons_env : «namespace».namespace mlstring mlstring (Nat × stamp) :=
  «namespace».nsAppend (sem_env.c scheme_to_cake_env_env_1) (sem_env.c init_env)

/- HOL4: ∀env.
    scheme_env_app env ⇔
    env.c = scheme_cons_env ∧
    ((∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «sadd») =
        SOME
          (Recclosure env_cl
             [(«sadd»,«k»,
               Fun «n»
                 (Fun «ts»
                    (Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                        (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «sadd»); Var (Short «k»)];
                                   App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «sadd»)) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «smul») =
        SOME
          (Recclosure env_cl
             [(«smul»,«k»,
               Fun «n»
                 (Fun «ts»
                    (Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                        (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «smul»); Var (Short «k»)];
                                   App (Arith Mul IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «smul»)) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «seqv») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                        (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                         Mat (Var (Short «ts''»))
                           [(Pcon (SOME (Short «[]»)) [],
                             Mat (Var (Short «t1»))
                               [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                                 Mat (Var (Short «t2»))
                                   [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                                     App Opapp
                                       [Var (Short «k»);
                                        Con (SOME (Short «SBool»)) [App Equality [Var (Short «n»); Var (Short «m»)]]]);
                                    (Pany,
                                     App Opapp
                                       [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                                (Pcon (SOME (Short «SBool»)) [Pvar «b»],
                                 Mat (Var (Short «t2»))
                                   [(Pcon (SOME (Short «SBool»)) [Pvar «b'»],
                                     App Opapp
                                       [Var (Short «k»);
                                        Con (SOME (Short «SBool»)) [App Equality [Var (Short «b»); Var (Short «b'»)]]]);
                                    (Pany,
                                     App Opapp
                                       [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                                (Pany,
                                 App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «cons») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t1»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                        (Pcon (SOME (Short «::»)) [Pvar «t2»; Pvar «ts''»],
                         Mat (Var (Short «ts''»))
                           [(Pcon (SOME (Short «[]»)) [],
                             Let (SOME «t»)
                               (Con (SOME (Short «PairP»)) [App AallocFixed [Var (Short «t1»); Var (Short «t2»)]])
                               (App Opapp [Var (Short «k»); Var (Short «t»)]));
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «car») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                             Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 0)])
                               (App Opapp [Var (Short «k»); Var (Short «t»)]));
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take car of non-pair»)])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «cdr») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «PairP»)) [Pvar «pp»],
                             Let (SOME «t») (App Asub [Var (Short «pp»); Lit (IntLit 1)])
                               (App Opapp [Var (Short «k»); Var (Short «t»)]));
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Can't take cdr of non-pair»)])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «isnull») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «Null»)) [],
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                            (Pany,
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «ispair») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «PairP»)) [Pany],
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «True»)) []]]);
                            (Pany,
                             App Opapp [Var (Short «k»); Con (SOME (Short «SBool»)) [Con (SOME (Short «False»)) []]])]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     (∃env_cl.
        env_cl.c = scheme_cons_env ∧
        nsLookup env.v (Short «throw») =
        SOME
          (Closure env_cl «k»
             (Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                     Mat (Var (Short «ts'»))
                       [(Pcon (SOME (Short «[]»)) [],App Opapp [Var (Short «k»); Var (Short «t»)]);
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])])))) ∧
     ∃env_cl.
       env_cl.c = scheme_cons_env ∧
       nsLookup env.v (Short «allocate_list») =
       SOME
         (Recclosure env_cl
            [(«allocate_list»,«ts»,
              Mat (Var (Short «ts»))
                [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Null»)) []);
                 (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                  Con (SOME (Short «PairP»))
                    [App AallocFixed [Var (Short «t»); App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]]])])]
            «allocate_list»)) ∧
    ∃env_sminus.
      env_sminus.c = scheme_cons_env ∧
      nsLookup env.v (Short «sminus») =
      SOME
        (Closure env_sminus «k»
           (Fun «ts»
              (Mat (Var (Short «ts»))
                 [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                  (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                   Mat (Var (Short «t»))
                     [(Pcon (SOME (Short «SNum»)) [Pvar «n»],
                       Mat (Var (Short «ts'»))
                         [(Pcon (SOME (Short «[]»)) [],
                           App Opapp
                             [Var (Short «k»);
                              Con (SOME (Short «SNum»)) [App (Arith Sub IntT) [Lit (IntLit 0); Var (Short «n»)]]]);
                          (Pany,
                           App Opapp
                             [App Opapp
                                [App Opapp
                                   [Var (Short «sadd»);
                                    Fun «t»
                                      (Mat (Var (Short «t»))
                                         [(Pcon (SOME (Short «SNum»)) [Pvar «m»],
                                           App Opapp
                                             [Var (Short «k»);
                                              Con (SOME (Short «SNum»))
                                                [App (Arith Sub IntT) [Var (Short «n»); Var (Short «m»)]]]);
                                          (Pany,App Opapp [Var (Short «k»); Var (Short «t»)])])]; Lit (IntLit 0)];
                              Var (Short «ts'»)])]);
                      (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])]))) ∧
      ∃env_sadd.
        env_sadd.c = scheme_cons_env ∧
        nsLookup env_sminus.v (Short «sadd») =
        SOME
          (Recclosure env_sadd
             [(«sadd»,«k»,
               Fun «n»
                 (Fun «ts»
                    (Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         App Opapp [Var (Short «k»); Con (SOME (Short «SNum»)) [Var (Short «n»)]]);
                        (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                         Mat (Var (Short «t»))
                           [(Pcon (SOME (Short «SNum»)) [Pvar «tn»],
                             App Opapp
                               [App Opapp
                                  [App Opapp [Var (Short «sadd»); Var (Short «k»)];
                                   App (Arith Add IntT) [Var (Short «n»); Var (Short «tn»)]]; Var (Short «ts'»)]);
                            (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arith-op applied to non-number»)])])])))] «sadd») -/
def scheme_env_app (env : sem_env v) : Prop :=
  sem_env.c env = scheme_cons_env ∧
    ((∃ env_cl,
          sem_env.c env_cl = scheme_cons_env ∧
            «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sadd"))) =
              some
                (Recclosure env_cl
                  [(implode (lit "sadd"), implode (lit "k"),
                      Fun (implode (lit "n"))
                        (Fun (implode (lit "ts"))
                          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                App Opapp
                                  [ast.Ident («namespace».Short (implode (lit "k"))),
                                    Con (some («namespace».Short (implode (lit "SNum"))))
                                      [ast.Ident («namespace».Short (implode (lit "n")))]]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                  [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "tn"))],
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [ast.Ident («namespace».Short (implode (lit "sadd"))),
                                                  ast.Ident («namespace».Short (implode (lit "k")))],
                                              App (Arith ast.Add IntT)
                                                [ast.Ident («namespace».Short (implode (lit "n"))),
                                                  ast.Ident («namespace».Short (implode (lit "tn")))]],
                                          ast.Ident («namespace».Short (implode (lit "ts'")))]),
                                    (Pany,
                                      Con (some («namespace».Short (implode (lit "Ex"))))
                                        [ast.Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
                  (implode (lit "sadd")))) ∧
        (∃ env_cl,
            sem_env.c env_cl = scheme_cons_env ∧
              «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "smul"))) =
                some
                  (Recclosure env_cl
                    [(implode (lit "smul"), implode (lit "k"),
                        Fun (implode (lit "n"))
                          (Fun (implode (lit "ts"))
                            (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "k"))),
                                      Con (some («namespace».Short (implode (lit "SNum"))))
                                        [ast.Ident («namespace».Short (implode (lit "n")))]]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                  Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                    [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                          [Pvar (implode (lit "tn"))],
                                        App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "smul"))),
                                                    ast.Ident («namespace».Short (implode (lit "k")))],
                                                App (Arith ast.Mul IntT)
                                                  [ast.Ident («namespace».Short (implode (lit "n"))),
                                                    ast.Ident («namespace».Short (implode (lit "tn")))]],
                                            ast.Ident («namespace».Short (implode (lit "ts'")))]),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [ast.Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
                    (implode (lit "smul")))) ∧
          (∃ env_cl,
              sem_env.c env_cl = scheme_cons_env ∧
                «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "seqv"))) =
                  some
                    (Closure env_cl (implode (lit "k"))
                      (Fun (implode (lit "ts"))
                        (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                              Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                                    Mat (ast.Ident («namespace».Short (implode (lit "ts''"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat (ast.Ident («namespace».Short (implode (lit "t1"))))
                                            [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                  [Pvar (implode (lit "n"))],
                                                Mat (ast.Ident («namespace».Short (implode (lit "t2"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                        [Pvar (implode (lit "m"))],
                                                      App Opapp
                                                        [ast.Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [App Equality
                                                                [ast.Ident («namespace».Short (implode (lit "n"))),
                                                                  ast.Ident («namespace».Short (implode (lit "m")))]]]),
                                                    (Pany,
                                                      App Opapp
                                                        [ast.Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [Con (some («namespace».Short (implode (lit "False"))))
                                                                []]])]),
                                              (Pcon (some («namespace».Short (implode (lit "SBool"))))
                                                  [Pvar (implode (lit "b"))],
                                                Mat (ast.Ident («namespace».Short (implode (lit "t2"))))
                                                  [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                                                        [Pvar (implode (lit "b'"))],
                                                      App Opapp
                                                        [ast.Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [App Equality
                                                                [ast.Ident («namespace».Short (implode (lit "b"))),
                                                                  ast.Ident
                                                                    («namespace».Short (implode (lit "b'")))]]]),
                                                    (Pany,
                                                      App Opapp
                                                        [ast.Ident («namespace».Short (implode (lit "k"))),
                                                          Con (some («namespace».Short (implode (lit "SBool"))))
                                                            [Con (some («namespace».Short (implode (lit "False"))))
                                                                []]])]),
                                              (Pany,
                                                App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "k"))),
                                                    Con (some («namespace».Short (implode (lit "SBool"))))
                                                      [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                        (Pany,
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])])))) ∧
            (∃ env_cl,
                sem_env.c env_cl = scheme_cons_env ∧
                  «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "cons"))) =
                    some
                      (Closure env_cl (implode (lit "k"))
                        (Fun (implode (lit "ts"))
                          (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                Con (some («namespace».Short (implode (lit "Ex"))))
                                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                              (Pcon (some («namespace».Short (implode (lit "::"))))
                                  [Pvar (implode (lit "t1")), Pvar (implode (lit "ts'"))],
                                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Ex"))))
                                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "t2")), Pvar (implode (lit "ts''"))],
                                      Mat (ast.Ident («namespace».Short (implode (lit "ts''"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Let (some (implode (lit "t")))
                                              (Con (some («namespace».Short (implode (lit "PairP"))))
                                                [App AallocFixed
                                                    [ast.Ident («namespace».Short (implode (lit "t1"))),
                                                      ast.Ident («namespace».Short (implode (lit "t2")))]])
                                              (App Opapp
                                                [ast.Ident («namespace».Short (implode (lit "k"))),
                                                  ast.Ident («namespace».Short (implode (lit "t")))])),
                                          (Pany,
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])])))) ∧
              (∃ env_cl,
                  sem_env.c env_cl = scheme_cons_env ∧
                    «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "car"))) =
                      some
                        (Closure env_cl (implode (lit "k"))
                          (Fun (implode (lit "ts"))
                            (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                              [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                  Con (some («namespace».Short (implode (lit "Ex"))))
                                    [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                                (Pcon (some («namespace».Short (implode (lit "::"))))
                                    [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                  Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                          [(Pcon (some («namespace».Short (implode (lit "PairP"))))
                                                [Pvar (implode (lit "pp"))],
                                              Let (some (implode (lit "t")))
                                                (App Asub
                                                  [ast.Ident («namespace».Short (implode (lit "pp"))),
                                                    ast.Lit (IntLit (int_of_num 0))])
                                                (App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Ident («namespace».Short (implode (lit "t")))])),
                                            (Pany,
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [ast.Lit (StrLit (implode (lit "Can't take car of non-pair")))])]),
                                      (Pany,
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                (∃ env_cl,
                    sem_env.c env_cl = scheme_cons_env ∧
                      «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "cdr"))) =
                        some
                          (Closure env_cl (implode (lit "k"))
                            (Fun (implode (lit "ts"))
                              (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                    Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                            [(Pcon (some («namespace».Short (implode (lit "PairP"))))
                                                  [Pvar (implode (lit "pp"))],
                                                Let (some (implode (lit "t")))
                                                  (App Asub
                                                    [ast.Ident («namespace».Short (implode (lit "pp"))),
                                                      ast.Lit (IntLit (int_of_num 1))])
                                                  (App Opapp
                                                    [ast.Ident («namespace».Short (implode (lit "k"))),
                                                      ast.Ident («namespace».Short (implode (lit "t")))])),
                                              (Pany,
                                                Con (some («namespace».Short (implode (lit "Ex"))))
                                                  [ast.Lit (StrLit (implode (lit "Can't take cdr of non-pair")))])]),
                                        (Pany,
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                  (∃ env_cl,
                      sem_env.c env_cl = scheme_cons_env ∧
                        «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "isnull"))) =
                          some
                            (Closure env_cl (implode (lit "k"))
                              (Fun (implode (lit "ts"))
                                (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      Con (some («namespace».Short (implode (lit "Ex"))))
                                        [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                                    (Pcon (some («namespace».Short (implode (lit "::"))))
                                        [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                      Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                              [(Pcon (some («namespace».Short (implode (lit "Null")))) [],
                                                  App Opapp
                                                    [ast.Ident («namespace».Short (implode (lit "k"))),
                                                      Con (some («namespace».Short (implode (lit "SBool"))))
                                                        [Con (some («namespace».Short (implode (lit "True")))) []]]),
                                                (Pany,
                                                  App Opapp
                                                    [ast.Ident («namespace».Short (implode (lit "k"))),
                                                      Con (some («namespace».Short (implode (lit "SBool"))))
                                                        [Con (some («namespace».Short (implode (lit "False")))) []]])]),
                                          (Pany,
                                            Con (some («namespace».Short (implode (lit "Ex"))))
                                              [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                    (∃ env_cl,
                        sem_env.c env_cl = scheme_cons_env ∧
                          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "ispair"))) =
                            some
                              (Closure env_cl (implode (lit "k"))
                                (Fun (implode (lit "ts"))
                                  (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                    [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                        Con (some («namespace».Short (implode (lit "Ex"))))
                                          [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                                      (Pcon (some («namespace».Short (implode (lit "::"))))
                                          [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                        Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                              Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                                [(Pcon (some («namespace».Short (implode (lit "PairP")))) [Pany],
                                                    App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "k"))),
                                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                                          [Con (some («namespace».Short (implode (lit "True")))) []]]),
                                                  (Pany,
                                                    App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "k"))),
                                                        Con (some («namespace».Short (implode (lit "SBool"))))
                                                          [Con (some («namespace».Short (implode (lit "False"))))
                                                              []]])]),
                                            (Pany,
                                              Con (some («namespace».Short (implode (lit "Ex"))))
                                                [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                      (∃ env_cl,
                          sem_env.c env_cl = scheme_cons_env ∧
                            «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "throw"))) =
                              some
                                (Closure env_cl (implode (lit "k"))
                                  (Fun (implode (lit "ts"))
                                    (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                                        (Pcon (some («namespace».Short (implode (lit "::"))))
                                            [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                          Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                            [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                                App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "k"))),
                                                    ast.Ident («namespace».Short (implode (lit "t")))]),
                                              (Pany,
                                                Con (some («namespace».Short (implode (lit "Ex"))))
                                                  [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])))) ∧
                        ∃ env_cl,
                          sem_env.c env_cl = scheme_cons_env ∧
                            «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "allocate_list"))) =
                              some
                                (Recclosure env_cl
                                  [(implode (lit "allocate_list"), implode (lit "ts"),
                                      Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                        [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                            Con (some («namespace».Short (implode (lit "Null")))) []),
                                          (Pcon (some («namespace».Short (implode (lit "::"))))
                                              [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                            Con (some («namespace».Short (implode (lit "PairP"))))
                                              [App AallocFixed
                                                  [ast.Ident («namespace».Short (implode (lit "t"))),
                                                    App Opapp
                                                      [ast.Ident («namespace».Short (implode (lit "allocate_list"))),
                                                        ast.Ident («namespace».Short (implode (lit "ts'")))]]])])]
                                  (implode (lit "allocate_list")))) ∧
      ∃ env_sminus,
        sem_env.c env_sminus = scheme_cons_env ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "sminus"))) =
              some
                (Closure env_sminus (implode (lit "k"))
                  (Fun (implode (lit "ts"))
                    (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "Ex"))))
                            [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                          Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                            [(Pcon (some («namespace».Short (implode (lit "SNum")))) [Pvar (implode (lit "n"))],
                                Mat (ast.Ident («namespace».Short (implode (lit "ts'"))))
                                  [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                      App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "k"))),
                                          Con (some («namespace».Short (implode (lit "SNum"))))
                                            [App (Arith ast.Sub IntT)
                                                [ast.Lit (IntLit (int_of_num 0)),
                                                  ast.Ident («namespace».Short (implode (lit "n")))]]]),
                                    (Pany,
                                      App Opapp
                                        [App Opapp
                                            [App Opapp
                                                [ast.Ident («namespace».Short (implode (lit "sadd"))),
                                                  Fun (implode (lit "t"))
                                                    (Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                                      [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                                            [Pvar (implode (lit "m"))],
                                                          App Opapp
                                                            [ast.Ident («namespace».Short (implode (lit "k"))),
                                                              Con (some («namespace».Short (implode (lit "SNum"))))
                                                                [App (Arith ast.Sub IntT)
                                                                    [ast.Ident («namespace».Short (implode (lit "n"))),
                                                                      ast.Ident
                                                                        («namespace».Short (implode (lit "m")))]]]),
                                                        (Pany,
                                                          App Opapp
                                                            [ast.Ident («namespace».Short (implode (lit "k"))),
                                                              ast.Ident («namespace».Short (implode (lit "t")))])])],
                                              ast.Lit (IntLit (int_of_num 0))],
                                          ast.Ident («namespace».Short (implode (lit "ts'")))])]),
                              (Pany,
                                Con (some («namespace».Short (implode (lit "Ex"))))
                                  [ast.Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])]))) ∧
            ∃ env_sadd,
              sem_env.c env_sadd = scheme_cons_env ∧
                «namespace».nsLookup (sem_env.v env_sminus) («namespace».Short (implode (lit "sadd"))) =
                  some
                    (Recclosure env_sadd
                      [(implode (lit "sadd"), implode (lit "k"),
                          Fun (implode (lit "n"))
                            (Fun (implode (lit "ts"))
                              (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    App Opapp
                                      [ast.Ident («namespace».Short (implode (lit "k"))),
                                        Con (some («namespace».Short (implode (lit "SNum"))))
                                          [ast.Ident («namespace».Short (implode (lit "n")))]]),
                                  (Pcon (some («namespace».Short (implode (lit "::"))))
                                      [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                                    Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                                      [(Pcon (some («namespace».Short (implode (lit "SNum"))))
                                            [Pvar (implode (lit "tn"))],
                                          App Opapp
                                            [App Opapp
                                                [App Opapp
                                                    [ast.Ident («namespace».Short (implode (lit "sadd"))),
                                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                                  App (Arith ast.Add IntT)
                                                    [ast.Ident («namespace».Short (implode (lit "n"))),
                                                      ast.Ident («namespace».Short (implode (lit "tn")))]],
                                              ast.Ident («namespace».Short (implode (lit "ts'")))]),
                                        (Pany,
                                          Con (some («namespace».Short (implode (lit "Ex"))))
                                            [ast.Lit (StrLit (implode (lit "Arith-op applied to non-number")))])])])))]
                      (implode (lit "sadd")))

/- HOL4: ∀env.
    scheme_env env ⇔
    env.c = scheme_cons_env ∧
    (∃env_app.
       scheme_env_app env_app ∧
       nsLookup env.v (Short «callcc») =
       SOME
         (Recclosure env_app
            [(«callcc»,«k»,
              Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
                     Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Let (SOME «k'»)
                           (Fun «t0»
                              (App Opapp
                                 [App Opapp [App Opapp [Var (Short «app»); Var (Short «k»)]; Var (Short «t»)];
                                  Con (SOME (Short «::»)) [Var (Short «t0»); Con (SOME (Short «[]»)) []]]))
                           (App Opapp [Var (Short «k'»); Con (SOME (Short «Throw»)) [Var (Short «k»)]]));
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])]));
             («app»,«k»,
              Fun «fn»
                (Mat (Var (Short «fn»))
                   [(Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SAdd»)) []],
                     App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMul»)) []],
                     App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit (IntLit 1)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMinus»)) []],
                     App Opapp [Var (Short «sminus»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],
                     App Opapp [Var (Short «seqv»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],
                     App Opapp [Var (Short «cons»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],
                     App Opapp [Var (Short «car»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],
                     App Opapp [Var (Short «cdr»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
                     App Opapp [Var (Short «isnull»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
                     App Opapp [Var (Short «ispair»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
                     App Opapp [Var (Short «callcc»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
                    (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «callcc») ∧
       nsLookup env.v (Short «app») =
       SOME
         (Recclosure env_app
            [(«callcc»,«k»,
              Fun «ts»
                (Mat (Var (Short «ts»))
                   [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)]);
                    (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts»],
                     Mat (Var (Short «ts»))
                       [(Pcon (SOME (Short «[]»)) [],
                         Let (SOME «k'»)
                           (Fun «t0»
                              (App Opapp
                                 [App Opapp [App Opapp [Var (Short «app»); Var (Short «k»)]; Var (Short «t»)];
                                  Con (SOME (Short «::»)) [Var (Short «t0»); Con (SOME (Short «[]»)) []]]))
                           (App Opapp [Var (Short «k'»); Con (SOME (Short «Throw»)) [Var (Short «k»)]]));
                        (Pany,Con (SOME (Short «Ex»)) [Lit (StrLit «Arity mismatch»)])])]));
             («app»,«k»,
              Fun «fn»
                (Mat (Var (Short «fn»))
                   [(Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SAdd»)) []],
                     App Opapp [App Opapp [Var (Short «sadd»); Var (Short «k»)]; Lit (IntLit 0)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMul»)) []],
                     App Opapp [App Opapp [Var (Short «smul»); Var (Short «k»)]; Lit (IntLit 1)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SMinus»)) []],
                     App Opapp [Var (Short «sminus»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «SEqv»)) []],
                     App Opapp [Var (Short «seqv»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cons»)) []],
                     App Opapp [Var (Short «cons»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Car»)) []],
                     App Opapp [Var (Short «car»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «Cdr»)) []],
                     App Opapp [Var (Short «cdr»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsNull»)) []],
                     App Opapp [Var (Short «isnull»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «IsPair»)) []],
                     App Opapp [Var (Short «ispair»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Prim»)) [Pcon (SOME (Short «CallCC»)) []],
                     App Opapp [Var (Short «callcc»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Proc»)) [Pvar «e»],App Opapp [Var (Short «e»); Var (Short «k»)]);
                    (Pcon (SOME (Short «Throw»)) [Pvar «k'»],App Opapp [Var (Short «throw»); Var (Short «k'»)]);
                    (Pany,Fun «_» (Con (SOME (Short «Ex»)) [Lit (StrLit «Not a procedure»)]))]))] «app»)) ∧
    ∃env_list.
      env_list.c = scheme_cons_env ∧
      nsLookup env.v (Short «allocate_list») =
      SOME
        (Recclosure env_list
           [(«allocate_list»,«ts»,
             Mat (Var (Short «ts»))
               [(Pcon (SOME (Short «[]»)) [],Con (SOME (Short «Null»)) []);
                (Pcon (SOME (Short «::»)) [Pvar «t»; Pvar «ts'»],
                 Con (SOME (Short «PairP»))
                   [App AallocFixed [Var (Short «t»); App Opapp [Var (Short «allocate_list»); Var (Short «ts'»)]]])])]
           «allocate_list») -/
def scheme_env (env : sem_env v) : Prop :=
  sem_env.c env = scheme_cons_env ∧
    (∃ env_app,
        scheme_env_app env_app ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "callcc"))) =
              some
                (Recclosure env_app
                  [(implode (lit "callcc"), implode (lit "k"),
                      Fun (implode (lit "ts"))
                        (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                              Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Let (some (implode (lit "k'")))
                                      (Fun (implode (lit "t0"))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "app"))),
                                                    ast.Ident («namespace».Short (implode (lit "k")))],
                                                ast.Ident («namespace».Short (implode (lit "t")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Ident («namespace».Short (implode (lit "t0"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                      (App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "k'"))),
                                          Con (some («namespace».Short (implode (lit "Throw"))))
                                            [ast.Ident («namespace».Short (implode (lit "k")))]])),
                                  (Pany,
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])),
                    (implode (lit "app"), implode (lit "k"),
                      Fun (implode (lit "fn"))
                        (Mat (ast.Ident («namespace».Short (implode (lit "fn"))))
                          [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                              App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "sadd"))),
                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                  ast.Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                              App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "smul"))),
                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                  ast.Lit (IntLit (int_of_num 1))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "sminus"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "seqv"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "cons"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "car"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "cdr"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "isnull"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "ispair"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "callcc"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "e"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "throw"))),
                                  ast.Ident («namespace».Short (implode (lit "k'")))]),
                            (Pany,
                              Fun (implode (lit "_"))
                                (Con (some («namespace».Short (implode (lit "Ex"))))
                                  [ast.Lit (StrLit (implode (lit "Not a procedure")))]))]))]
                  (implode (lit "callcc"))) ∧
            «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "app"))) =
              some
                (Recclosure env_app
                  [(implode (lit "callcc"), implode (lit "k"),
                      Fun (implode (lit "ts"))
                        (Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                          [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                              Con (some («namespace».Short (implode (lit "Ex"))))
                                [ast.Lit (StrLit (implode (lit "Arity mismatch")))]),
                            (Pcon (some («namespace».Short (implode (lit "::"))))
                                [Pvar (implode (lit "t")), Pvar (implode (lit "ts"))],
                              Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                                [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                                    Let (some (implode (lit "k'")))
                                      (Fun (implode (lit "t0"))
                                        (App Opapp
                                          [App Opapp
                                              [App Opapp
                                                  [ast.Ident («namespace».Short (implode (lit "app"))),
                                                    ast.Ident («namespace».Short (implode (lit "k")))],
                                                ast.Ident («namespace».Short (implode (lit "t")))],
                                            Con (some («namespace».Short (implode (lit "::"))))
                                              [ast.Ident («namespace».Short (implode (lit "t0"))),
                                                Con (some («namespace».Short (implode (lit "[]")))) []]]))
                                      (App Opapp
                                        [ast.Ident («namespace».Short (implode (lit "k'"))),
                                          Con (some («namespace».Short (implode (lit "Throw"))))
                                            [ast.Ident («namespace».Short (implode (lit "k")))]])),
                                  (Pany,
                                    Con (some («namespace».Short (implode (lit "Ex"))))
                                      [ast.Lit (StrLit (implode (lit "Arity mismatch")))])])])),
                    (implode (lit "app"), implode (lit "k"),
                      Fun (implode (lit "fn"))
                        (Mat (ast.Ident («namespace».Short (implode (lit "fn"))))
                          [(Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SAdd")))) []],
                              App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "sadd"))),
                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                  ast.Lit (IntLit (int_of_num 0))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SMul")))) []],
                              App Opapp
                                [App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "smul"))),
                                      ast.Ident («namespace».Short (implode (lit "k")))],
                                  ast.Lit (IntLit (int_of_num 1))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SMinus")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "sminus"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "SEqv")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "seqv"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "Cons")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "cons"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "Car")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "car"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "Cdr")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "cdr"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "IsNull")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "isnull"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "IsPair")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "ispair"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Prim"))))
                                [Pcon (some («namespace».Short (implode (lit "CallCC")))) []],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "callcc"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Proc")))) [Pvar (implode (lit "e"))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "e"))),
                                  ast.Ident («namespace».Short (implode (lit "k")))]),
                            (Pcon (some («namespace».Short (implode (lit "Throw")))) [Pvar (implode (lit "k'"))],
                              App Opapp
                                [ast.Ident («namespace».Short (implode (lit "throw"))),
                                  ast.Ident («namespace».Short (implode (lit "k'")))]),
                            (Pany,
                              Fun (implode (lit "_"))
                                (Con (some («namespace».Short (implode (lit "Ex"))))
                                  [ast.Lit (StrLit (implode (lit "Not a procedure")))]))]))]
                  (implode (lit "app")))) ∧
      ∃ env_list,
        sem_env.c env_list = scheme_cons_env ∧
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "allocate_list"))) =
            some
              (Recclosure env_list
                [(implode (lit "allocate_list"), implode (lit "ts"),
                    Mat (ast.Ident («namespace».Short (implode (lit "ts"))))
                      [(Pcon (some («namespace».Short (implode (lit "[]")))) [],
                          Con (some («namespace».Short (implode (lit "Null")))) []),
                        (Pcon (some («namespace».Short (implode (lit "::"))))
                            [Pvar (implode (lit "t")), Pvar (implode (lit "ts'"))],
                          Con (some («namespace».Short (implode (lit "PairP"))))
                            [App AallocFixed
                                [ast.Ident («namespace».Short (implode (lit "t"))),
                                  App Opapp
                                    [ast.Ident («namespace».Short (implode (lit "allocate_list"))),
                                      ast.Ident («namespace».Short (implode (lit "ts'")))]]])])]
                (implode (lit "allocate_list")))

/- HOL4: scheme_conses =
  [«Throw»; «Proc»; «Ex»; «Wrong»; «PairP»; «Null»; «Prim»; «SBool»; «SNum»; «IsPair»; «IsNull»; «Cdr»; «Car»; «Cons»;
   «CallCC»; «SEqv»; «SMinus»; «SMul»; «SAdd»; «Some»; «None»; «::»; «[]»; «True»; «False»; «Subscript»; «Div»; «Chr»;
   «Bind»] -/
def scheme_conses : List mlstring :=
  [implode (lit "Throw"), implode (lit "Proc"), implode (lit "Ex"), implode (lit "Wrong"), implode (lit "PairP"),
    implode (lit "Null"), implode (lit "Prim"), implode (lit "SBool"), implode (lit "SNum"), implode (lit "IsPair"),
    implode (lit "IsNull"), implode (lit "Cdr"), implode (lit "Car"), implode (lit "Cons"), implode (lit "CallCC"),
    implode (lit "SEqv"), implode (lit "SMinus"), implode (lit "SMul"), implode (lit "SAdd"), implode (lit "Some"),
    implode (lit "None"), implode (lit "::"), implode (lit "[]"), implode (lit "True"), implode (lit "False"),
    implode (lit "Subscript"), implode (lit "Div"), implode (lit "Chr"), implode (lit "Bind")]

/- HOL4: scheme_runtime_funs =
  [«sadd»; «smul»; «sminus»; «seqv»; «cons»; «car»; «cdr»; «isnull»; «ispair»; «throw»; «allocate_list»; «callcc»;
   «app»] -/
def scheme_runtime_funs : List mlstring :=
  [implode (lit "sadd"), implode (lit "smul"), implode (lit "sminus"), implode (lit "seqv"), implode (lit "cons"),
    implode (lit "car"), implode (lit "cdr"), implode (lit "isnull"), implode (lit "ispair"), implode (lit "throw"),
    implode (lit "allocate_list"), implode (lit "callcc"), implode (lit "app")]

/- HOL4: ∀con. scheme_typestamp con = SND (THE (nsLookup scheme_cons_env (Short con))) -/
def scheme_typestamp (con : mlstring) : stamp :=
  Prod.snd (THE («namespace».nsLookup scheme_cons_env («namespace».Short con)))

/- HOL4: vcons_list [] = Conv (SOME (TypeStamp «[]» 1 0)) [] ∧
  ∀v vs. vcons_list (v::vs) = Conv (SOME (TypeStamp «::» 1 1)) [v; vcons_list vs] -/
def vcons_list : List semanticPrimitives.v → semanticPrimitives.v
  | [] => Conv (some (TypeStamp (implode (lit "[]")) 1 0)) []
  | v :: vs => Conv (some (TypeStamp (implode (lit "::")) 1 1)) [v, vcons_list vs]

/- HOL4: (∀v vs. cps_app_ts (v::vs) = (let (t,ts) = cps_app_ts vs in («t» ^ toString (SUC (LENGTH ts)),t::ts))) ∧
  cps_app_ts [] = («t0»,[]) -/
def cps_app_ts {α : Type} : List α → mlstring × List mlstring
  | v :: vs =>
    let (t, ts) := cps_app_ts vs;
    (strcat (implode (lit "t")) (num_to_str (Nat.succ (LENGTH ts))), t :: ts)
  | [] => (implode (lit "t0"), [])

/- HOL4: bool_val_rel T (Conv (SOME (scheme_typestamp «True»)) []) ∧ bool_val_rel F (Conv (SOME (scheme_typestamp «False»)) []) -/
inductive bool_val_rel : Prop → v → Prop where
  | rule1 : bool_val_rel True (Conv (some (scheme_typestamp (implode (lit "True")))) [])
  | rule2 : bool_val_rel False (Conv (some (scheme_typestamp (implode (lit "False")))) [])

/- HOL4: ∀se env. FEVERY (λ(x,l). nsLookup env.v (Short («var» ^ x)) = SOME (Loc T l)) se ⇒ env_rel se env -/
inductive env_rel : fmap mlstring Nat → sem_env v → Prop where
  | rule1 : ∀ (se : fmap mlstring Nat) (env : sem_env v),
        FEVERY
            (fun (x, l) =>
              «namespace».nsLookup (sem_env.v env) («namespace».Short (strcat (implode (lit "var")) x)) = some (Loc True l))
            se →
          env_rel se env

/- HOL4: prim_val_rel SAdd (Conv (SOME (scheme_typestamp «SAdd»)) []) ∧
  prim_val_rel SMul (Conv (SOME (scheme_typestamp «SMul»)) []) ∧
  prim_val_rel SMinus (Conv (SOME (scheme_typestamp «SMinus»)) []) ∧
  prim_val_rel SEqv (Conv (SOME (scheme_typestamp «SEqv»)) []) ∧
  prim_val_rel CallCC (Conv (SOME (scheme_typestamp «CallCC»)) []) ∧
  prim_val_rel Cons (Conv (SOME (scheme_typestamp «Cons»)) []) ∧
  prim_val_rel Car (Conv (SOME (scheme_typestamp «Car»)) []) ∧
  prim_val_rel Cdr (Conv (SOME (scheme_typestamp «Cdr»)) []) ∧
  prim_val_rel IsNull (Conv (SOME (scheme_typestamp «IsNull»)) []) ∧
  prim_val_rel IsPair (Conv (SOME (scheme_typestamp «IsPair»)) []) -/
inductive prim_val_rel : prim → v → Prop where
  | rule1 : prim_val_rel prim.SAdd (Conv (some (scheme_typestamp (implode (lit "SAdd")))) [])
  | rule2 : prim_val_rel prim.SMul (Conv (some (scheme_typestamp (implode (lit "SMul")))) [])
  | rule3 : prim_val_rel prim.SMinus (Conv (some (scheme_typestamp (implode (lit "SMinus")))) [])
  | rule4 : prim_val_rel prim.SEqv (Conv (some (scheme_typestamp (implode (lit "SEqv")))) [])
  | rule5 : prim_val_rel prim.CallCC (Conv (some (scheme_typestamp (implode (lit "CallCC")))) [])
  | rule6 : prim_val_rel prim.Cons (Conv (some (scheme_typestamp (implode (lit "Cons")))) [])
  | rule7 : prim_val_rel prim.Car (Conv (some (scheme_typestamp (implode (lit "Car")))) [])
  | rule8 : prim_val_rel prim.Cdr (Conv (some (scheme_typestamp (implode (lit "Cdr")))) [])
  | rule9 : prim_val_rel prim.IsNull (Conv (some (scheme_typestamp (implode (lit "IsNull")))) [])
  | rule10 : prim_val_rel prim.IsPair (Conv (some (scheme_typestamp (implode (lit "IsPair")))) [])

/- HOL4: (∀b mlb. bool_val_rel b mlb ⇒ ml_v_vals (SBool b) (Conv (SOME (scheme_typestamp «SBool»)) [mlb])) ∧
  (∀i. ml_v_vals (SNum i) (Conv (SOME (scheme_typestamp «SNum»)) [Litv (IntLit i)])) ∧
  (∀mlprim prim. prim_val_rel prim mlprim ⇒ ml_v_vals (Prim prim) (Conv (SOME (scheme_typestamp «Prim»)) [mlprim])) ∧
  (∀s. ml_v_vals (Wrong s) (Conv (SOME (scheme_typestamp «Wrong»)) [Litv (StrLit (implode s))])) ∧
  (∀e env se xp xs.
     scheme_env env ∧ env_rel se env ⇒
     ml_v_vals (Proc se xs xp e)
       (Conv (SOME (scheme_typestamp «Proc»)) [Closure env «k» (Fun «ts» (proc_ml xs xp (cps_transform e «k»)))])) ∧
  (∀ks kv. cont_rel ks kv ⇒ ml_v_vals (Throw ks) (Conv (SOME (scheme_typestamp «Throw»)) [kv])) ∧
  (∀l. ml_v_vals (PairP l) (Conv (SOME (scheme_typestamp «PairP»)) [Loc T l])) ∧
  ml_v_vals Null (Conv (SOME (scheme_typestamp «Null»)) []) ∧
  (∀env. scheme_env env ⇒ cont_rel [] (Closure env «t» (Var (Short «t»)))) ∧
  (∀env fe ks kv se te.
     cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ scheme_env env ∧ env_rel se env ⇒
     cont_rel ((se,CondK te fe)::ks)
       (Closure env «t»
          (Mat (Var (Short «t»))
             [(Pcon (SOME (Short «SBool»)) [Pcon (SOME (Short «False»)) []],cps_transform fe «k»);
              (Pany,cps_transform te «k»)]))) ∧
  (∀env es inner ks kv se.
     cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ inner = cps_transform_app (Var (Short «t»)) [] es «k» ∧
     scheme_env env ∧ env_rel se env ⇒
     cont_rel ((se,ApplyK NONE es)::ks) (Closure env «t» inner)) ∧
  (∀env es fn inner ks kv mlfn mlvs se t ts vs.
     cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ (t,ts) = cps_app_ts vs ∧
     inner = cps_transform_app (Var (Short «t»)) (MAP (Var ∘ Short) (t::ts)) es «k» ∧ ml_v_vals fn mlfn ∧
     nsLookup env.v (Short «t») = SOME mlfn ∧ LIST_REL ml_v_vals vs mlvs ∧
     LIST_REL (λx mlv. nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧ scheme_env env ∧ env_rel se env ⇒
     cont_rel ((se,ApplyK (SOME (fn,vs)) es)::ks) (Closure env t inner)) ∧
  (∀e env es inner ks kv se.
     cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ inner = cps_transform_seq «k» es e ∧ scheme_env env ∧
     env_rel se env ⇒
     cont_rel ((se,BeginK es e)::ks) (Closure env «_» inner)) ∧
  (∀env inner ks kv se x.
     cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ inner = refunc_set (Var (Short «t»)) «k» x ∧
     scheme_env env ∧ env_rel se env ⇒
     cont_rel ((se,SetK x)::ks) (Closure env «t» inner)) ∧
  ∀bs e env inner ks kv mlvs se t ts x xvs.
    cont_rel ks kv ∧ nsLookup env.v (Short «k») = SOME kv ∧ (t,ts) = cps_app_ts xvs ∧
    inner = cps_transform_letinit ((x,Var (Short t))::ZIP (MAP FST xvs,MAP (Var ∘ Short) ts)) bs e «k» ∧
    LIST_REL ml_v_vals (MAP SND xvs) mlvs ∧ LIST_REL (λx mlv. nsLookup env.v (Short x) = SOME mlv) ts mlvs ∧
    scheme_env env ∧ env_rel se env ⇒
    cont_rel ((se,LetinitK xvs x bs e)::ks) (Closure env t inner) -/
mutual
inductive ml_v_vals : val → v → Prop where
  | rule1 : ∀ (b : Prop) (mlb : v),
        bool_val_rel b mlb → ml_v_vals (val.SBool b) (Conv (some (scheme_typestamp (implode (lit "SBool")))) [mlb])
  | rule2 : ∀ (i : Int), ml_v_vals (val.SNum i) (Conv (some (scheme_typestamp (implode (lit "SNum")))) [Litv (IntLit i)])
  | rule3 : ∀ (mlprim : v) (prim : prim),
        prim_val_rel prim mlprim →
          ml_v_vals (val.Prim prim) (Conv (some (scheme_typestamp (implode (lit "Prim")))) [mlprim])
  | rule4 : ∀ (s : List char),
        ml_v_vals (val.Wrong s) (Conv (some (scheme_typestamp (implode (lit "Wrong")))) [Litv (StrLit (implode s))])
  | rule5 : ∀ (e : scheme_ast.exp) (env : sem_env v) (se : fmap mlstring Nat) (xp : Option mlstring) (xs : List mlstring),
        scheme_env env ∧ env_rel se env →
          ml_v_vals (val.Proc se xs xp e)
            (Conv (some (scheme_typestamp (implode (lit "Proc"))))
              [Closure env (implode (lit "k"))
                  (Fun (implode (lit "ts")) (proc_ml xs xp (cps_transform e (implode (lit "k")))))])
  | rule6 : ∀ (ks : List (fmap mlstring Nat × cont)) (kv : v),
        cont_rel ks kv → ml_v_vals (val.Throw ks) (Conv (some (scheme_typestamp (implode (lit "Throw")))) [kv])
  | rule7 : ∀ (l : Nat), ml_v_vals (val.PairP l) (Conv (some (scheme_typestamp (implode (lit "PairP")))) [Loc True l])
  | rule8 : ml_v_vals val.Null (Conv (some (scheme_typestamp (implode (lit "Null")))) [])
inductive cont_rel : List (fmap mlstring Nat × cont) → v → Prop where
  | rule9 : ∀ (env : sem_env v),
        scheme_env env → cont_rel [] (Closure env (implode (lit "t")) (ast.Ident («namespace».Short (implode (lit "t")))))
  | rule10 : ∀ (env : sem_env v) (fe : scheme_ast.exp) (ks : List (fmap mlstring Nat × cont)) (kv : v) (se : fmap mlstring Nat)
        (te : scheme_ast.exp),
        cont_rel ks kv →
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv →
            scheme_env env →
              env_rel se env →
                cont_rel ((se, cont.CondK te fe) :: ks)
                  (Closure env (implode (lit "t"))
                    (Mat (ast.Ident («namespace».Short (implode (lit "t"))))
                      [(Pcon (some («namespace».Short (implode (lit "SBool"))))
                            [Pcon (some («namespace».Short (implode (lit "False")))) []],
                          cps_transform fe (implode (lit "k"))),
                        (Pany, cps_transform te (implode (lit "k")))]))
  | rule11 : ∀ (env : sem_env v) (es : List scheme_ast.exp) (inner : ast.exp) (ks : List (fmap mlstring Nat × cont)) (kv : v)
        (se : fmap mlstring Nat),
        cont_rel ks kv →
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv →
            inner = cps_transform_app (ast.Ident («namespace».Short (implode (lit "t")))) [] es (implode (lit "k")) →
              scheme_env env →
                env_rel se env → cont_rel ((se, cont.ApplyK none es) :: ks) (Closure env (implode (lit "t")) inner)
  | rule12 : ∀ (env : sem_env v) (es : List scheme_ast.exp) (fn : val) (inner : ast.exp) (ks : List (fmap mlstring Nat × cont))
        (kv mlfn : v) (mlvs : List v) (se : fmap mlstring Nat) (t : mlstring) (ts : List mlstring) (vs : List val),
        cont_rel ks kv →
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv →
            (t, ts) = cps_app_ts vs →
              inner =
                  cps_transform_app (ast.Ident («namespace».Short (implode (lit "t"))))
                    (MAP (ast.Ident ∘ «namespace».Short) (t :: ts)) es (implode (lit "k")) →
                ml_v_vals fn mlfn →
                  «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "t"))) = some mlfn →
                    List.length vs = List.length mlvs →
                      (∀ (x : val) (y : v), (x, y) ∈ List.zip vs mlvs → ml_v_vals x y) →
                        LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some mlv) ts
                            mlvs →
                          scheme_env env →
                            env_rel se env → cont_rel ((se, cont.ApplyK (some (fn, vs)) es) :: ks) (Closure env t inner)
  | rule13 : ∀ (e : scheme_ast.exp) (env : sem_env v) (es : List scheme_ast.exp) (inner : ast.exp)
        (ks : List (fmap mlstring Nat × cont)) (kv : v) (se : fmap mlstring Nat),
        cont_rel ks kv →
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv →
            inner = cps_transform_seq (implode (lit "k")) es e →
              scheme_env env →
                env_rel se env → cont_rel ((se, cont.BeginK es e) :: ks) (Closure env (implode (lit "_")) inner)
  | rule14 : ∀ (env : sem_env v) (inner : ast.exp) (ks : List (fmap mlstring Nat × cont)) (kv : v) (se : fmap mlstring Nat)
        (x : mlstring),
        cont_rel ks kv →
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv →
            inner = refunc_set (ast.Ident («namespace».Short (implode (lit "t")))) (implode (lit "k")) x →
              scheme_env env → env_rel se env → cont_rel ((se, cont.SetK x) :: ks) (Closure env (implode (lit "t")) inner)
  | rule15 : ∀ (bs : List (mlstring × scheme_ast.exp)) (e : scheme_ast.exp) (env : sem_env v) (inner : ast.exp)
        (ks : List (fmap mlstring Nat × cont)) (kv : v) (mlvs : List v) (se : fmap mlstring Nat) (t : mlstring)
        (ts : List mlstring) (x : mlstring) (xvs : List (mlstring × val)),
        cont_rel ks kv →
          «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv →
            (t, ts) = cps_app_ts xvs →
              inner =
                  cps_transform_letinit
                    ((x, ast.Ident («namespace».Short t)) :: ZIP (MAP Prod.fst xvs, MAP (ast.Ident ∘ «namespace».Short) ts))
                    bs e (implode (lit "k")) →
                List.length (MAP Prod.snd xvs : List val) = List.length mlvs →
                  (∀ (x : val) (y : v), (x, y) ∈ (List.zip (MAP Prod.snd xvs) mlvs : List (val × v)) → ml_v_vals x y) →
                    LIST_REL (fun x mlv => «namespace».nsLookup (sem_env.v env) («namespace».Short x) = some mlv) ts mlvs →
                      scheme_env env →
                        env_rel se env → cont_rel ((se, cont.LetinitK xvs x bs e) :: ks) (Closure env t inner)
end

/- HOL4: ∀st env e v. trivial_eval st env e v ⇔ evaluate st env [e] = (st,Rval [v]) -/
def trivial_eval {α : Type} (st : state α) (env : sem_env semanticPrimitives.v) (e : ast.exp) (v : semanticPrimitives.v) : Prop :=
  evaluate st env [e] = (st, Rval [v])

/- HOL4: ∀st.
    (∀env k kv mlv v ve.
       ml_v_vals v mlv ∧ (∀st. trivial_eval st env ve mlv) ∧ nsLookup env.v (Short k) = SOME kv ⇒
       cps_rel st (Val v) k env kv (App Opapp [Var (Short k); ve])) ∧
    (∀e env kv senv var.
       nsLookup env.v (Short «k») = SOME kv ∧ scheme_env env ∧ env_rel senv env ⇒
       cps_rel st (Exp senv e) var env kv (cps_transform e «k»)) ∧
    ∀env kv s var.
      env.c = scheme_cons_env ⇒ cps_rel st (Exception s) var env kv (Con (SOME (Short «Ex»)) [Lit (StrLit s)]) -/
inductive cps_rel : {α : Type} → state α → e_or_v → mlstring → sem_env v → v → ast.exp → Prop where
  | rule1 : ∀ (st : state α) (env : sem_env v) (k : mlstring) (kv mlv : v) (v : val) (ve : ast.exp),
        ml_v_vals v mlv ∧
            (∀ (st : state α), trivial_eval st env ve mlv) ∧
              «namespace».nsLookup (sem_env.v env) («namespace».Short k) = some kv →
          cps_rel st (e_or_v.Val v) k env kv (App Opapp [ast.Ident («namespace».Short k), ve])
  | rule2 : ∀ (st : state α) (e : scheme_ast.exp) (env : sem_env v) (kv : v) (senv : fmap mlstring Nat) (var : mlstring),
        «namespace».nsLookup (sem_env.v env) («namespace».Short (implode (lit "k"))) = some kv ∧
            scheme_env env ∧ env_rel senv env →
          cps_rel st (e_or_v.Exp senv e) var env kv (cps_transform e (implode (lit "k")))
  | rule3 : ∀ (st : state α) (env : sem_env v) (kv : v) (s var : mlstring),
        sem_env.c env = scheme_cons_env →
          cps_rel st (e_or_v.Exception s) var env kv
            (Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit s)])

/- HOL4: ∀st mlenv mle st' mlenv' mle' ck.
    eval_eq st mlenv mle st' mlenv' mle' ck ⇔
    ∀start. evaluate (st with clock := ck + start) mlenv [mle] = evaluate (st' with clock := start) mlenv' [mle'] -/
def eval_eq {α : Type} (st : state α) (mlenv : sem_env v) (mle : ast.exp) (st' : state α) (mlenv' : sem_env v) (mle' : ast.exp) (ck : Nat) : Prop :=
  ∀ (start : Nat),
    evaluate { st with clock := ck + start } mlenv [mle] = evaluate { st' with clock := start } mlenv' [mle']

/- HOL4: ∀st env k mlv. val_eval st env k mlv = evaluate st env [App Opapp [Var (Short k); mlv]] -/
def val_eval {α : Type} (st : state α) (env : sem_env v) (k : mlstring) (mlv : ast.exp) : state α × result (List v) v :=
  evaluate st env [App Opapp [ast.Ident («namespace».Short k), mlv]]

/- HOL4: ∀st env e k. exp_eval st env e k = evaluate st env [cps_transform e k] -/
def exp_eval {α : Type} (st : state α) (env : sem_env v) (e : scheme_ast.exp) (k : mlstring) : state α × result (List v) v :=
  evaluate st env [cps_transform e k]

/- HOL4: ∀st env s. ex_eval st env s = evaluate st env [Con (SOME (Short «Ex»)) [Lit (StrLit s)]] -/
def ex_eval {α : Type} (st : state α) (env : sem_env v) (s : mlstring) : state α × result (List v) v :=
  evaluate st env [Con (some («namespace».Short (implode (lit "Ex")))) [ast.Lit (StrLit s)]]

/- HOL4: ∀mlenv xs l.
    letpreinit_mlenv mlenv xs l =
    mlenv with
    v :=
      nsAppend (Bind (REVERSE (MAP (λp. («var» ^ FST p,Loc T (l + SND p))) (ZIP (xs,GENLIST I (LENGTH xs))))) [])
        mlenv.v -/
def letpreinit_mlenv (mlenv : sem_env v) (xs : List mlstring) (l : Nat) : sem_env v :=
  { mlenv with
    v :=
      «namespace».nsAppend
        («namespace».Bind
          (REVERSE
            (MAP (fun p => (strcat (implode (lit "var")) (Prod.fst p), Loc True (l + Prod.snd p)))
              (ZIP (xs, GENLIST I (LENGTH xs)))))
          [])
        (sem_env.v mlenv) }

/- HOL4: store_entry_rel (Mut NONE) (Refv (Conv (SOME (scheme_typestamp «None»)) [])) ∧
  (∀mlv v. ml_v_vals v mlv ⇒ store_entry_rel (Mut (SOME v)) (Refv (Conv (SOME (scheme_typestamp «Some»)) [mlv]))) ∧
  ∀mlv1 mlv2 v1 v2. ml_v_vals v1 mlv1 ∧ ml_v_vals v2 mlv2 ⇒ store_entry_rel (Pair (v1,v2)) (Varray [mlv1; mlv2]) -/
inductive store_entry_rel : store_entry → store_v v → Prop where
  | rule1 : store_entry_rel (store_entry.Mut none) (Refv (Conv (some (scheme_typestamp (implode (lit "None")))) []))
  | rule2 : ∀ (mlv : v) (v : val),
        ml_v_vals v mlv →
          store_entry_rel (store_entry.Mut (some v)) (Refv (Conv (some (scheme_typestamp (implode (lit "Some")))) [mlv]))
  | rule3 : ∀ (mlv1 mlv2 : v) (v1 v2 : val),
        ml_v_vals v1 mlv1 ∧ ml_v_vals v2 mlv2 → store_entry_rel (store_entry.Pair (v1, v2)) (Varray [mlv1, mlv2])

/- HOL4: lex_scheme_exp_order =
  inv_image ($< LEX $< LEX $<)
    (λe.
       case e of
         Exp v4 e' =>
           (1,exp_size e',
            case e' of
              Apply v18 v19 => 0
            | Lit v20 => 0
            | Cond v21 v22 v23 => 0
            | Ident v24 => 0
            | Lambda v25 v26 v27 => 0
            | Begin v28 v29 => 0
            | Set v30 v31 => 0
            | Letrec v32 v33 => 0
            | Letrecstar v34 v35 => 1)
       | Val v6 => (0,0,0)
       | Exception v7 => (0,0,0)) -/
def lex_scheme_exp_order : e_or_v → e_or_v → Prop :=
  inv_image (LEX LT.lt (LEX LT.lt LT.lt)) fun e =>
    match e with
    | .Exp _ e' =>
      ((1, exp_size e',
        match e' with
        | .Letrecstar _ _ => 1
        | _ => 0))
    | _ => (0, 0, 0)

/- HOL4: lex_sim_order = $< LEX lex_scheme_exp_order -/
def lex_sim_order : Nat × e_or_v → Nat × e_or_v → Prop := LEX LT.lt lex_scheme_exp_order

/- HOL4: (∀v. scheme_exp_unique_decomp (Lit v) ⇔ T) ∧ (∀xs xp e. scheme_exp_unique_decomp (Lambda xs xp e) ⇔ T) ∧
  (∀x. scheme_exp_unique_decomp (Ident x) ⇔ T) ∧
  (∀t f c. scheme_exp_unique_decomp (Cond c t f) ⇔ scheme_exp_unique_decomp c) ∧
  (∀fn args. scheme_exp_unique_decomp (Apply fn args) ⇔ scheme_exp_unique_decomp fn) ∧
  (∀e. scheme_exp_unique_decomp (Begin [] e) ⇔ scheme_exp_unique_decomp e) ∧
  (∀es e' e. scheme_exp_unique_decomp (Begin (e::es) e') ⇔ scheme_exp_unique_decomp e) ∧
  (∀x e. scheme_exp_unique_decomp (Set x e) ⇔ scheme_exp_unique_decomp e) ∧
  (∀e. scheme_exp_unique_decomp (Letrec [] e) ⇔ scheme_exp_unique_decomp e) ∧
  (∀x e' e bs. scheme_exp_unique_decomp (Letrec ((x,e)::bs) e') ⇔ scheme_exp_unique_decomp e) ∧
  (∀e. scheme_exp_unique_decomp (Letrecstar [] e) ⇔ scheme_exp_unique_decomp e) ∧
  ∀x e' e bs. scheme_exp_unique_decomp (Letrecstar ((x,e)::bs) e') ⇔ scheme_exp_unique_decomp e -/
def scheme_exp_unique_decomp : scheme_ast.exp → Prop
  | scheme_ast.exp.Lit v => True
  | scheme_ast.exp.Lambda xs xp e => True
  | scheme_ast.exp.Ident x => True
  | scheme_ast.exp.Cond c t f => scheme_exp_unique_decomp c
  | scheme_ast.exp.Apply fn args => scheme_exp_unique_decomp fn
  | scheme_ast.exp.Begin [] e => scheme_exp_unique_decomp e
  | scheme_ast.exp.Begin (e :: es) e' => scheme_exp_unique_decomp e
  | scheme_ast.exp.Set x e => scheme_exp_unique_decomp e
  | scheme_ast.exp.Letrec [] e => scheme_exp_unique_decomp e
  | scheme_ast.exp.Letrec ((x, e) :: bs) e' => scheme_exp_unique_decomp e
  | scheme_ast.exp.Letrecstar [] e => scheme_exp_unique_decomp e
  | scheme_ast.exp.Letrecstar ((x, e) :: bs) e' => scheme_exp_unique_decomp e

end scheme_to_cakeProof
